import FvapiProof.Store.CostAdmission
import Fvapi.Store.Queue

/-! E-A40 C3b / E-A54: the drain's guard charge over admitted tickets stays within the
active-batch limit. (1) `traverse_sub_adm` = the refinement of `traverseAdm` back to the frozen
`traverse` (store.md): over drain observations `D` that `Agree` with the admission view `V`
(every key `V` holds is in `D` with the same bytes or missing there; a key `V` lacks is free: a
later-staged blob of any bytes), every key the drain walk reads, the certified analysis walk
read; `admissionKeys_facts`: per command, plus every record key reached is present in `V`.
(2) `charged_le_admission`: per command, `chargedBytes` over `D` ≤ the admitted
`admissionBytes` (owned drain blobs are owned in `V` or charged their largest assertion).
(3) `charged_le_sum`: a batch ≤ the sum of its single commands (per-command ownership; double
counting) given the batch header ≤ the commands' frame headers; `drain_charge_le` composes;
`drainPrefix_le`: the FIFO prefix's retained sum ≤ `batch_retained_bytes`. Premises, as theorem
arguments: `Agree` (the driver keeps staged bytes and creates each own audit with its expected
bytes), resident growth (a predecessor's seal can drop a reached history node: C3c's rule B
discharges it behind a waiting ticket, a head ticket needs `hhead`) and the header bound (the
enqueue header holds op + a 32-character ticket + the command). -/


open private Fvapi.Store.fittingPrefix from Fvapi.Store.Queue

namespace FvapiProof.Store.AdmissionWalk

open Fvapi.Json Fvapi.Store

variable {hash : Fvapi.Store.Hash}

/-! ### Caches -/

theorem cached_blacken (c : ReadCache) (k k' : ObjectKey) :
    cached (blacken c k) k' = (cached c k').map fun e =>
      if e.key = k then { e with shade := .black } else e := by
  unfold cached blacken
  rw [List.find?_map]
  congr 1
  congr 1
  funext e
  simp only [Function.comp_apply]
  split <;> rfl

theorem cached_append (c : ReadCache) (e : CacheEntry) (k : ObjectKey) :
    cached (c ++ [e]) k = (cached c k).or (if e.key == k then some e else none) := by
  unfold cached
  rw [List.find?_append]
  cases h : e.key == k <;> simp [List.find?, h]

/-- The drain cache holds every analysis entry, plus entries for blob keys the view lacks. -/
structure CacheRel (V : ObjectObservations) (cacheD cacheV : ReadCache) : Prop where
  sub : ∀ k e, cached cacheV k = some e → cached cacheD k = some e
  extra : ∀ k e, cached cacheD k = some e → cached cacheV k = none →
    V k = .missing ∧ k.space = .blob

theorem CacheRel.blacken {V : ObjectObservations} {cacheD cacheV : ReadCache}
    (rel : CacheRel V cacheD cacheV) (key : ObjectKey) :
    CacheRel V (Fvapi.Store.blacken cacheD key) (Fvapi.Store.blacken cacheV key) where
  sub k e h := by
    rw [cached_blacken] at h ⊢
    obtain ⟨e₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [rel.sub k e₀ h₀]
    rfl
  extra k e h hv := by
    rw [cached_blacken] at h hv
    obtain ⟨e₀, h₀, _⟩ := Option.map_eq_some_iff.mp h
    exact rel.extra k e₀ h₀ (Option.map_eq_none_iff.mp hv)

/-- Both walks cache the same newly read entry. -/
theorem CacheRel.push {V : ObjectObservations} {cacheD cacheV : ReadCache}
    (rel : CacheRel V cacheD cacheV) {key : ObjectKey} (hD : cached cacheD key = none)
    (entry : CacheEntry) (hk : entry.key = key) :
    CacheRel V (cacheD ++ [entry]) (cacheV ++ [entry]) where
  sub k e h := by
    rw [cached_append] at h ⊢
    cases hv : cached cacheV k with
    | some e₀ =>
      rw [hv] at h
      rw [rel.sub k e₀ hv]
      exact h
    | none =>
      rw [hv] at h
      have hd : cached cacheD k = none := by
        by_cases same : key = k
        · rw [← same]; exact hD
        · cases hdk : cached cacheD k with
          | none => rfl
          | some e₁ => exact absurd (rel.extra k e₁ hdk hv) (by
              intro ⟨_, _⟩
              simp [hk, same] at h)
      rw [hd]
      exact h
  extra k e h hv := by
    rw [cached_append] at h hv
    cases hdk : cached cacheD k with
    | some e₁ =>
      cases hvk : cached cacheV k with
      | some _ => rw [hvk] at hv; simp at hv
      | none => exact rel.extra k e₁ hdk hvk
    | none =>
      rw [hdk] at h
      cases hvk : cached cacheV k with
      | some _ => rw [hvk] at hv; simp at hv
      | none =>
        rw [hvk] at hv
        simp only [Option.none_or] at h hv
        rw [h] at hv
        simp at hv

/-- The drain alone caches a blob key the view lacks (then blackens it). -/
theorem CacheRel.pushExtra {V : ObjectObservations} {cacheD cacheV : ReadCache}
    (rel : CacheRel V cacheD cacheV) {key : ObjectKey} (hV : cached cacheV key = none)
    (hmiss : V key = .missing) (hblob : key.space = .blob) (bytes : Bytes) :
    CacheRel V (Fvapi.Store.blacken (cacheD ++ [⟨key, bytes, .gray⟩]) key) cacheV where
  sub k e h := by
    rw [cached_blacken, cached_append, rel.sub k e h]
    simp only [Option.some_or, Option.map_some]
    have hne : k ≠ key := fun same => by rw [same, hV] at h; simp at h
    have hek : e.key = k := by
      have := List.find?_some h
      simpa using this
    simp [hek, hne]
  extra k e h hv := by
    rw [cached_blacken, cached_append] at h
    by_cases same : k = key
    · subst same
      exact ⟨hmiss, hblob⟩
    · cases hdk : cached cacheD k with
      | some e₁ => exact rel.extra k e₁ hdk hv
      | none =>
        rw [hdk] at h
        simp [Ne.symm same] at h

/-! ### One step of each walk (`enter` of a valid reference at key `objectKey reference`) -/

section Steps
variable (hash : Hash) (O : ObjectObservations) (fuel : Nat) (cache : ReadCache)
  (reference : ObjectRef) (rest : List VisitTask) (readsRev : List ObjectKey)

theorem trav_finish (key : ObjectKey) :
    traverse hash O fuel cache (.finish key :: rest) readsRev =
      traverse hash O fuel (blacken cache key) rest readsRev := by
  conv => lhs; unfold traverse

theorem trav_invalid (h : ¬ reference.Valid) :
    traverse hash O fuel cache (.enter reference :: rest) readsRev =
      (.error (.corrupt .reference), readsRev.reverse) := by
  conv => lhs; unfold traverse
  simp [h]

theorem trav_hit_stop (entry : CacheEntry) (valid : reference.Valid)
    (hc : cached cache (objectKey reference) = some entry)
    (stop : (∃ e, readObject hash reference (.bytes entry.bytes) = .error e) ∨
      ((∃ v, readObject hash reference (.bytes entry.bytes) = .ok v) ∧ entry.shade = .gray)) :
    (traverse hash O fuel cache (.enter reference :: rest) readsRev).2 = readsRev.reverse := by
  conv => lhs; unfold traverse
  rcases stop with ⟨e, he⟩ | ⟨⟨v, hv⟩, hg⟩
  · simp [valid, hc, he]
  · simp [valid, hc, hv, hg]

theorem trav_hit_cont (entry : CacheEntry) (valid : reference.Valid)
    (hc : cached cache (objectKey reference) = some entry) (v : ObjectValue)
    (hv : readObject hash reference (.bytes entry.bytes) = .ok v) (hg : entry.shade ≠ .gray) :
    traverse hash O fuel cache (.enter reference :: rest) readsRev =
      traverse hash O fuel cache rest readsRev := by
  conv => lhs; unfold traverse
  simp [valid, hc, hv, hg]

theorem trav_miss_err (valid : reference.Valid) (hc : cached cache (objectKey reference) = none)
    (e : ReadError) (he : readObject hash reference (O (objectKey reference)) = .error e) :
    (traverse hash O fuel cache (.enter reference :: rest) readsRev).2 =
      (objectKey reference :: readsRev).reverse := by
  conv => lhs; unfold traverse
  simp [valid, hc, he]

theorem trav_miss_zero (valid : reference.Valid) (hc : cached cache (objectKey reference) = none)
    (v : ObjectValue) (hv : readObject hash reference (O (objectKey reference)) = .ok v) :
    (traverse hash O 0 cache (.enter reference :: rest) readsRev).2 =
      (objectKey reference :: readsRev).reverse := by
  conv => lhs; unfold traverse
  simp only [valid, not_true_eq_false, ↓reduceIte, hc, hv]
  split <;> rfl

theorem trav_miss_read (valid : reference.Valid) (hc : cached cache (objectKey reference) = none)
    (v : ObjectValue) (hv : readObject hash reference (O (objectKey reference)) = .ok v)
    (b : Bytes) (hs : O (objectKey reference) = .bytes b) (m : Nat) :
    traverse hash O (m + 1) cache (.enter reference :: rest) readsRev =
      traverse hash O m (cache ++ [⟨objectKey reference, b, .gray⟩])
        ((valueEdges v).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
        (objectKey reference :: readsRev) := by
  rw [hs] at hv
  conv => lhs; unfold traverse
  simp [valid, hc, hs, hv]

theorem adm_invalid (h : ¬ reference.Valid) :
    traverseAdm hash O fuel cache (.enter reference :: rest) readsRev = some readsRev.reverse := by
  conv => lhs; unfold traverseAdm
  simp [h]

theorem adm_hit_stop (entry : CacheEntry) (valid : reference.Valid)
    (hc : cached cache (objectKey reference) = some entry)
    (stop : (∃ e, readObject hash reference (.bytes entry.bytes) = .error e) ∨
      ((∃ v, readObject hash reference (.bytes entry.bytes) = .ok v) ∧ entry.shade = .gray)) :
    traverseAdm hash O fuel cache (.enter reference :: rest) readsRev = some readsRev.reverse := by
  conv => lhs; unfold traverseAdm
  rcases stop with ⟨e, he⟩ | ⟨⟨v, hv⟩, hg⟩
  · simp [valid, hc, he]
  · simp [valid, hc, hv, hg]

theorem adm_hit_cont (entry : CacheEntry) (valid : reference.Valid)
    (hc : cached cache (objectKey reference) = some entry) (v : ObjectValue)
    (hv : readObject hash reference (.bytes entry.bytes) = .ok v) (hg : entry.shade ≠ .gray) :
    traverseAdm hash O fuel cache (.enter reference :: rest) readsRev =
      traverseAdm hash O fuel cache rest readsRev := by
  conv => lhs; unfold traverseAdm
  simp [valid, hc, hv, hg]

theorem adm_miss_blob (r : BlobRef) (valid : (ObjectRef.blob r).Valid)
    (hc : cached cache (objectKey (.blob r)) = none) (hs : O (objectKey (.blob r)) = .missing) :
    traverseAdm hash O fuel cache (.enter (.blob r) :: rest) readsRev =
      traverseAdm hash O fuel cache rest (objectKey (.blob r) :: readsRev) := by
  conv => lhs; unfold traverseAdm
  simp [valid, hc, hs, readObject]

theorem adm_miss_record (r : AnyRecordRef) (valid : (ObjectRef.record r).Valid)
    (hc : cached cache (objectKey (.record r)) = none) (hs : O (objectKey (.record r)) = .missing) :
    traverseAdm hash O fuel cache (.enter (.record r) :: rest) readsRev = none := by
  conv => lhs; unfold traverseAdm
  simp [valid, hc, hs, readObject]

theorem adm_miss_stop (valid : reference.Valid) (hc : cached cache (objectKey reference) = none)
    (hs : O (objectKey reference) ≠ .missing) (e : ReadError)
    (he : readObject hash reference (O (objectKey reference)) = .error e) :
    traverseAdm hash O fuel cache (.enter reference :: rest) readsRev =
      some (objectKey reference :: readsRev).reverse := by
  conv => lhs; unfold traverseAdm
  simp only [valid, not_true_eq_false, ↓reduceIte, hc, he]

theorem adm_miss_zero (valid : reference.Valid) (hc : cached cache (objectKey reference) = none)
    (v : ObjectValue) (hv : readObject hash reference (O (objectKey reference)) = .ok v) :
    traverseAdm hash O 0 cache (.enter reference :: rest) readsRev =
      some (objectKey reference :: readsRev).reverse := by
  conv => lhs; unfold traverseAdm
  simp only [valid, not_true_eq_false, ↓reduceIte, hc, hv]
  split <;> rfl

theorem adm_miss_read (valid : reference.Valid) (hc : cached cache (objectKey reference) = none)
    (v : ObjectValue) (hv : readObject hash reference (O (objectKey reference)) = .ok v)
    (b : Bytes) (hs : O (objectKey reference) = .bytes b) (m : Nat) :
    traverseAdm hash O (m + 1) cache (.enter reference :: rest) readsRev =
      traverseAdm hash O m (cache ++ [⟨objectKey reference, b, .gray⟩])
        ((valueEdges v).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
        (objectKey reference :: readsRev) := by
  rw [hs] at hv
  conv => lhs; unfold traverseAdm
  simp [valid, hc, hs, hv]

end Steps

/-- A successful read observed bytes. -/
theorem readObject_ok_bytes {hash : Hash} {ref : ObjectRef} {source : SourceRead}
    {v : ObjectValue} (h : readObject hash ref source = .ok v) : ∃ b, source = .bytes b := by
  cases source with
  | bytes b => exact ⟨b, rfl⟩
  | missing => unfold readObject at h; split at h <;> simp at h
  | wrongNode => unfold readObject at h; split at h <;> simp at h
  | io operation errno secondary => unfold readObject at h; split at h <;> simp at h

/-- A blob reference's successful read is a blob value (no edges) over the source bytes. -/
theorem readObject_blob_ok {hash : Hash} {r : BlobRef} {source : SourceRead} {v : ObjectValue}
    (h : readObject hash (.blob r) source = .ok v) : ∃ b, source = .bytes b ∧ v = .blob b := by
  obtain ⟨b, rfl⟩ := readObject_ok_bytes h
  refine ⟨b, rfl, ?_⟩
  unfold readObject at h
  split at h
  · simp at h
  · simp only [] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Except.ok.injEq] at h
        exact h.symm

/-! ### The simulation -/

/-- The drain observations agree with the admission view: a key the view holds is in the drain
with the same bytes or missing there; a key the view lacks is unconstrained. -/
def Agree (D V : ObjectObservations) : Prop :=
  ∀ k, V k = .missing ∨ D k = V k ∨ D k = .missing

theorem adm_finish (hash : Hash) (V : ObjectObservations) (fuel : Nat) (cache : ReadCache)
    (key : ObjectKey) (rest : List VisitTask) (readsRev : List ObjectKey) :
    traverseAdm hash V fuel cache (.finish key :: rest) readsRev =
      traverseAdm hash V fuel (blacken cache key) rest readsRev := by
  conv => lhs; unfold traverseAdm

theorem adm_nil (hash : Hash) (V : ObjectObservations) (fuel : Nat) (cache : ReadCache)
    (readsRev : List ObjectKey) :
    traverseAdm hash V fuel cache [] readsRev = some readsRev.reverse := by
  conv => lhs; unfold traverseAdm

theorem trav_nil (hash : Hash) (D : ObjectObservations) (fuel : Nat) (cache : ReadCache)
    (readsRev : List ObjectKey) :
    (traverse hash D fuel cache [] readsRev).2 = readsRev.reverse := by
  conv => lhs; unfold traverse

/-- The analysis walk keeps every read it already made. -/
theorem traverseAdm_mono (hash : Hash) (V : ObjectObservations) (fuel : Nat) (cache : ReadCache)
    (tasks : List VisitTask) (readsRev reads : List ObjectKey)
    (h : traverseAdm hash V fuel cache tasks readsRev = some reads) :
    ∀ k ∈ readsRev, k ∈ reads := by
  intro k hk
  match tasks with
  | [] =>
    rw [adm_nil] at h
    cases h
    exact List.mem_reverse.mpr hk
  | .finish key :: rest =>
    rw [adm_finish] at h
    exact traverseAdm_mono hash V fuel (blacken cache key) rest readsRev reads h k hk
  | .enter reference :: rest =>
    by_cases valid : reference.Valid
    · rcases hc : cached cache (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (V (objectKey reference)) with err | value
        · by_cases hm : V (objectKey reference) = .missing
          · cases reference with
            | blob r =>
              rw [adm_miss_blob _ _ _ _ _ _ r valid hc hm] at h
              exact traverseAdm_mono hash V fuel cache rest _ reads h k (List.mem_cons_of_mem _ hk)
            | record r =>
              rw [adm_miss_record _ _ _ _ _ _ r valid hc hm] at h
              cases h
          · rw [adm_miss_stop _ _ _ _ _ _ _ valid hc hm err hr] at h
            cases h
            exact List.mem_reverse.mpr (List.mem_cons_of_mem _ hk)
        · obtain ⟨b, hb⟩ := readObject_ok_bytes hr
          revert h
          match hf : fuel with
          | 0 =>
            intro h
            rw [adm_miss_zero _ _ _ _ _ _ valid hc value hr] at h
            cases h
            exact List.mem_reverse.mpr (List.mem_cons_of_mem _ hk)
          | m + 1 =>
            intro h
            rw [adm_miss_read _ _ _ _ _ _ valid hc value hr b hb m] at h
            exact traverseAdm_mono hash V m _ _ _ reads h k (List.mem_cons_of_mem _ hk)
      · rcases hr : readObject hash reference (.bytes entry.bytes) with err | value
        · rw [adm_hit_stop _ _ _ _ _ _ _ entry valid hc (.inl ⟨err, hr⟩)] at h
          cases h
          exact List.mem_reverse.mpr hk
        · by_cases hg : entry.shade = .gray
          · rw [adm_hit_stop _ _ _ _ _ _ _ entry valid hc (.inr ⟨⟨value, hr⟩, hg⟩)] at h
            cases h
            exact List.mem_reverse.mpr hk
          · rw [adm_hit_cont _ _ _ _ _ _ _ entry valid hc value hr hg] at h
            exact traverseAdm_mono hash V fuel cache rest readsRev reads h k hk
    · rw [adm_invalid _ _ _ _ _ _ _ valid] at h
      cases h
      exact List.mem_reverse.mpr hk
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- A key the analysis walk misses in its cache ends in its reads (with all earlier reads). -/
theorem adm_miss_reads (hash : Hash) (V : ObjectObservations) (fuel : Nat) (cache : ReadCache)
    (reference : ObjectRef) (rest : List VisitTask) (readsRev reads : List ObjectKey)
    (valid : reference.Valid) (hc : cached cache (objectKey reference) = none)
    (h : traverseAdm hash V fuel cache (.enter reference :: rest) readsRev = some reads) :
    ∀ k ∈ objectKey reference :: readsRev, k ∈ reads := by
  intro k hk
  rcases hr : readObject hash reference (V (objectKey reference)) with err | value
  · by_cases hm : V (objectKey reference) = .missing
    · cases reference with
      | blob r =>
        rw [adm_miss_blob _ _ _ _ _ _ r valid hc hm] at h
        exact traverseAdm_mono hash V fuel cache rest _ reads h k hk
      | record r =>
        rw [adm_miss_record _ _ _ _ _ _ r valid hc hm] at h
        cases h
    · rw [adm_miss_stop _ _ _ _ _ _ _ valid hc hm err hr] at h
      cases h
      exact List.mem_reverse.mpr hk
  · obtain ⟨b, hb⟩ := readObject_ok_bytes hr
    cases fuel with
    | zero =>
      rw [adm_miss_zero _ _ _ _ _ _ valid hc value hr] at h
      cases h
      exact List.mem_reverse.mpr hk
    | succ m =>
      rw [adm_miss_read _ _ _ _ _ _ valid hc value hr b hb m] at h
      exact traverseAdm_mono hash V m _ _ _ reads h k hk

theorem objectKey_space_blob {reference : ObjectRef} (h : (objectKey reference).space = .blob) :
    ∃ r, reference = .blob r := by
  cases reference with
  | blob r => exact ⟨r, rfl⟩
  | record r => simp [objectKey] at h

/-- The drain walk's reads ⊆ the analysis walk's reads (`traverseAdm` refines `traverse`). -/
theorem traverse_sub_adm (hash : Hash) (D V : ObjectObservations) (agree : Agree D V)
    (fuelV fuelD : Nat) (cacheV cacheD : ReadCache) (tasks : List VisitTask)
    (readsRevV readsRevD reads : List ObjectKey) (hfuel : fuelD ≤ fuelV)
    (rel : CacheRel V cacheD cacheV) (hreads : ∀ k ∈ readsRevD, k ∈ readsRevV)
    (h : traverseAdm hash V fuelV cacheV tasks readsRevV = some reads) :
    ∀ k ∈ (traverse hash D fuelD cacheD tasks readsRevD).2, k ∈ reads := by
  have mono := traverseAdm_mono hash V fuelV cacheV tasks readsRevV reads h
  match tasks with
  | [] =>
    intro k hk
    rw [trav_nil, List.mem_reverse] at hk
    exact mono k (hreads k hk)
  | .finish key :: rest =>
    rw [trav_finish]
    rw [adm_finish] at h
    exact traverse_sub_adm hash D V agree fuelV fuelD (blacken cacheV key) (blacken cacheD key)
      rest readsRevV readsRevD reads hfuel (rel.blacken key) hreads h
  | .enter reference :: rest =>
    intro k hk
    by_cases valid : reference.Valid
    · rcases hcV : cached cacheV (objectKey reference) with _ | entry
      · have seen := adm_miss_reads hash V fuelV cacheV reference rest readsRevV reads valid hcV h
        rcases hcD : cached cacheD (objectKey reference) with _ | entryD
        · rcases hrD : readObject hash reference (D (objectKey reference)) with errD | valueD
          · rw [trav_miss_err _ _ _ _ _ _ _ valid hcD errD hrD, List.mem_reverse] at hk
            rcases List.mem_cons.mp hk with rfl | hk
            · exact seen _ List.mem_cons_self
            · exact seen k (List.mem_cons_of_mem _ (hreads k hk))
          · obtain ⟨b, hb⟩ := readObject_ok_bytes hrD
            have stop : k ∈ (objectKey reference :: readsRevD).reverse → k ∈ reads := by
              intro hk'
              rcases List.mem_cons.mp (List.mem_reverse.mp hk') with rfl | hk'
              · exact seen _ List.mem_cons_self
              · exact seen k (List.mem_cons_of_mem _ (hreads k hk'))
            by_cases hm : V (objectKey reference) = .missing
            · obtain ⟨r, rfl⟩ := objectKey_space_blob (reference := reference) (by
                cases reference with
                | blob r => rfl
                | record r =>
                  rw [adm_miss_record _ _ _ _ _ _ r valid hcV hm] at h
                  cases h)
              obtain ⟨_, _, rfl⟩ := readObject_blob_ok hrD
              rw [adm_miss_blob _ _ _ _ _ _ r valid hcV hm] at h
              revert hk
              match fuelD with
              | 0 =>
                intro hk
                rw [trav_miss_zero _ _ _ _ _ _ valid hcD _ hrD] at hk
                exact stop hk
              | m + 1 =>
                intro hk
                rw [trav_miss_read _ _ _ _ _ _ valid hcD _ hrD b hb m] at hk
                simp only [valueEdges, List.map_nil, List.nil_append] at hk
                rw [trav_finish] at hk
                exact traverse_sub_adm hash D V agree fuelV m cacheV
                  (blacken (cacheD ++ [⟨objectKey (.blob r), b, .gray⟩]) (objectKey (.blob r)))
                  rest (objectKey (.blob r) :: readsRevV) (objectKey (.blob r) :: readsRevD) reads
                  (by omega) (rel.pushExtra hcV hm rfl b)
                  (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (hreads x hx)) h k hk
            · have hV : V (objectKey reference) = .bytes b := by
                rcases agree (objectKey reference) with h₁ | h₁ | h₁
                · exact absurd h₁ hm
                · rw [← h₁, hb]
                · rw [hb] at h₁; cases h₁
              have hrV : readObject hash reference (V (objectKey reference)) = .ok valueD := by
                rw [hV, ← hb]; exact hrD
              revert h hk
              match hfV : fuelV, hfD : fuelD with
              | 0, fuelD =>
                intro h hk
                have : fuelD = 0 := by omega
                subst this
                rw [trav_miss_zero _ _ _ _ _ _ valid hcD _ hrD] at hk
                exact stop hk
              | n + 1, 0 =>
                intro h hk
                rw [trav_miss_zero _ _ _ _ _ _ valid hcD _ hrD] at hk
                exact stop hk
              | n + 1, m + 1 =>
                intro h hk
                rw [adm_miss_read _ _ _ _ _ _ valid hcV _ hrV b hV n] at h
                rw [trav_miss_read _ _ _ _ _ _ valid hcD _ hrD b hb m] at hk
                exact traverse_sub_adm hash D V agree n m
                  (cacheV ++ [⟨objectKey reference, b, .gray⟩])
                  (cacheD ++ [⟨objectKey reference, b, .gray⟩]) _
                  (objectKey reference :: readsRevV) (objectKey reference :: readsRevD) reads
                  (by omega) (rel.push hcD _ rfl)
                  (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (hreads x hx)) h k hk
        · obtain ⟨hm, hblob⟩ := rel.extra _ entryD hcD hcV
          obtain ⟨r, rfl⟩ := objectKey_space_blob hblob
          rw [adm_miss_blob _ _ _ _ _ _ r valid hcV hm] at h
          rcases hr : readObject hash (.blob r) (.bytes entryD.bytes) with err | value
          · rw [trav_hit_stop _ _ _ _ _ _ _ entryD valid hcD (.inl ⟨err, hr⟩),
              List.mem_reverse] at hk
            exact seen k (List.mem_cons_of_mem _ (hreads k hk))
          · by_cases hg : entryD.shade = .gray
            · rw [trav_hit_stop _ _ _ _ _ _ _ entryD valid hcD (.inr ⟨⟨value, hr⟩, hg⟩),
                List.mem_reverse] at hk
              exact seen k (List.mem_cons_of_mem _ (hreads k hk))
            · rw [trav_hit_cont _ _ _ _ _ _ _ entryD valid hcD value hr hg] at hk
              exact traverse_sub_adm hash D V agree fuelV fuelD cacheV cacheD rest
                (objectKey (.blob r) :: readsRevV) readsRevD reads hfuel rel
                (fun x hx => List.mem_cons_of_mem _ (hreads x hx)) h k hk
      · have hcD := rel.sub _ entry hcV
        rcases hr : readObject hash reference (.bytes entry.bytes) with err | value
        · rw [trav_hit_stop _ _ _ _ _ _ _ entry valid hcD (.inl ⟨err, hr⟩), List.mem_reverse] at hk
          exact mono k (hreads k hk)
        · by_cases hg : entry.shade = .gray
          · rw [trav_hit_stop _ _ _ _ _ _ _ entry valid hcD (.inr ⟨⟨value, hr⟩, hg⟩),
              List.mem_reverse] at hk
            exact mono k (hreads k hk)
          · rw [trav_hit_cont _ _ _ _ _ _ _ entry valid hcD value hr hg] at hk
            rw [adm_hit_cont _ _ _ _ _ _ _ entry valid hcV value hr hg] at h
            exact traverse_sub_adm hash D V agree fuelV fuelD cacheV cacheD rest readsRevV
              readsRevD reads hfuel rel hreads h k hk
    · rw [trav_invalid _ _ _ _ _ _ _ valid, List.mem_reverse] at hk
      exact mono k (hreads k hk)
termination_by (fuelV, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- Per root reference: every key the drain's `visitList` reads, `visitAdm` read. -/
theorem visitList_sub_visitAdm (hash : Hash) (D V : ObjectObservations) (agree : Agree D V)
    (reference : ObjectRef) (reads : List ObjectKey)
    (h : visitAdm hash V [reference] = some reads) :
    ∀ k ∈ (visitList hash D [] [reference]).2, k ∈ reads :=
  traverse_sub_adm hash D V agree _ _ [] [] _ [] [] reads (Nat.le_refl _)
    ⟨fun _ _ h => by simp [cached] at h, fun _ _ h => by simp [cached] at h⟩
    (fun _ h => h) h

/-- Every key the analysis walk adds is present in the view or a blob key: an absent record
reached makes the walk uncertified. -/
theorem traverseAdm_pushed (hash : Hash) (V : ObjectObservations) (fuel : Nat) (cache : ReadCache)
    (tasks : List VisitTask) (readsRev reads : List ObjectKey)
    (h : traverseAdm hash V fuel cache tasks readsRev = some reads) :
    ∀ k ∈ reads, k ∈ readsRev ∨ V k ≠ .missing ∨ k.space = .blob := by
  intro k hk
  match tasks with
  | [] =>
    rw [adm_nil] at h
    cases h
    exact .inl (List.mem_reverse.mp hk)
  | .finish key :: rest =>
    rw [adm_finish] at h
    exact traverseAdm_pushed hash V fuel (blacken cache key) rest readsRev reads h k hk
  | .enter reference :: rest =>
    by_cases valid : reference.Valid
    · rcases hc : cached cache (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (V (objectKey reference)) with err | value
        · by_cases hm : V (objectKey reference) = .missing
          · cases reference with
            | blob r =>
              rw [adm_miss_blob _ _ _ _ _ _ r valid hc hm] at h
              rcases traverseAdm_pushed hash V fuel cache rest _ reads h k hk with h₁ | h₁
              · rcases List.mem_cons.mp h₁ with rfl | h₁
                · exact .inr (.inr rfl)
                · exact .inl h₁
              · exact .inr h₁
            | record r =>
              rw [adm_miss_record _ _ _ _ _ _ r valid hc hm] at h
              cases h
          · rw [adm_miss_stop _ _ _ _ _ _ _ valid hc hm err hr] at h
            cases h
            rcases List.mem_cons.mp (List.mem_reverse.mp hk) with rfl | h₁
            · exact .inr (.inl hm)
            · exact .inl h₁
        · obtain ⟨b, hb⟩ := readObject_ok_bytes hr
          have present : V (objectKey reference) ≠ .missing := by rw [hb]; simp
          revert h
          match hf : fuel with
          | 0 =>
            intro h
            rw [adm_miss_zero _ _ _ _ _ _ valid hc value hr] at h
            cases h
            rcases List.mem_cons.mp (List.mem_reverse.mp hk) with rfl | h₁
            · exact .inr (.inl present)
            · exact .inl h₁
          | m + 1 =>
            intro h
            rw [adm_miss_read _ _ _ _ _ _ valid hc value hr b hb m] at h
            rcases traverseAdm_pushed hash V m _ _ _ reads h k hk with h₁ | h₁
            · rcases List.mem_cons.mp h₁ with rfl | h₁
              · exact .inr (.inl present)
              · exact .inl h₁
            · exact .inr h₁
      · rcases hr : readObject hash reference (.bytes entry.bytes) with err | value
        · rw [adm_hit_stop _ _ _ _ _ _ _ entry valid hc (.inl ⟨err, hr⟩)] at h
          cases h
          exact .inl (List.mem_reverse.mp hk)
        · by_cases hg : entry.shade = .gray
          · rw [adm_hit_stop _ _ _ _ _ _ _ entry valid hc (.inr ⟨⟨value, hr⟩, hg⟩)] at h
            cases h
            exact .inl (List.mem_reverse.mp hk)
          · rw [adm_hit_cont _ _ _ _ _ _ _ entry valid hc value hr hg] at h
            exact traverseAdm_pushed hash V fuel cache rest readsRev reads h k hk
    · rw [adm_invalid _ _ _ _ _ _ _ valid] at h
      cases h
      exact .inl (List.mem_reverse.mp hk)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

theorem mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ls : List β), l.mapM f = some ls → ∀ a ∈ l, ∃ b ∈ ls, f a = some b
  | [], _, _, a, ha => by simp at ha
  | x :: l, ls, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some bs =>
        simp only [hx, hl, Option.pure_def, Option.some.injEq, bind, Option.bind] at h
        subst h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨b, List.mem_cons_self, hx⟩
        · obtain ⟨b', hb', hf⟩ := mapM_some f l bs hl a ha
          exact ⟨b', List.mem_cons_of_mem _ hb', hf⟩

theorem mapM_some_rev {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ls : List β), l.mapM f = some ls → ∀ b ∈ ls, ∃ a ∈ l, f a = some b
  | [], ls, h, b, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp at hb
  | x :: l, ls, h, b, hb => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some ys =>
        simp only [hx, hl, Option.pure_def, Option.some.injEq, bind, Option.bind] at h
        subst h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨a, ha, hf⟩ := mapM_some_rev f l ys hl b hb
          exact ⟨a, List.mem_cons_of_mem _ ha, hf⟩

/-- The analysis keys of a certified command: every key the drain observes for it, and every
record key among them present in the view. -/
theorem admissionKeys_facts (D V : ObjectObservations) (agree : Agree D V) (c : Value)
    (keys : List ObjectKey) (h : DevBudget.admissionKeys hash V c = some keys) :
    (∀ k ∈ DevBudget.keysOver hash D c, k ∈ keys) ∧
      (∀ k ∈ keys, V k ≠ .missing ∨ k.space = .blob) ∧ keys.Nodup := by
  unfold DevBudget.admissionKeys at h
  rcases hm : (references c).mapM (fun reference => visitAdm hash V [reference]) with _ | ls
  · rw [hm] at h
    cases h
  · rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨fun k hk => ?_, fun k hk => ?_, FvapiProof.Store.CostGuard.eraseDups_nodup _⟩
    · unfold DevBudget.keysOver at hk
      rw [List.mem_eraseDups, List.mem_flatMap] at hk
      obtain ⟨r, hr, hk⟩ := hk
      obtain ⟨x, hx, hv⟩ := mapM_some _ _ ls hm r hr
      rw [List.mem_eraseDups, List.mem_flatten]
      exact ⟨x, hx, visitList_sub_visitAdm hash D V agree r x hv k hk⟩
    · rw [List.mem_eraseDups, List.mem_flatten] at hk
      obtain ⟨x, hx, hk⟩ := hk
      obtain ⟨r, _, hv⟩ := mapM_some_rev _ _ ls hm x hx
      unfold visitAdm at hv
      rcases traverseAdm_pushed hash V _ _ _ [] x hv k hk with h₁ | h₁
      · simp at h₁
      · exact h₁

/-! ### Per command: the drain's guard charge ≤ the admitted analysis charge -/

theorem mem_ownedKeys (O : ObjectObservations) (keys : List ObjectKey)
    (asserted : List ObjectRef) (k : ObjectKey) :
    k ∈ DevBudget.ownedKeys O keys asserted ↔
      ∃ r ∈ asserted, objectKey r = k ∧ k ∈ keys ∧ DevBudget.storedLength O k = r.bytes := by
  unfold DevBudget.ownedKeys
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      rw [Bool.and_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem, beq_iff_eq] at hc
      exact ⟨r, hr, rfl, hc.1, hc.2⟩
    · cases h
  · rintro ⟨r, hr, rfl, hk, hl⟩
    refine ⟨r, hr, ?_⟩
    have hc : ((Std.HashSet.ofList keys).contains (objectKey r) &&
        DevBudget.storedLength O (objectKey r) == r.bytes) = true := by
      rw [Bool.and_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem, beq_iff_eq]
      exact ⟨hk, hl⟩
    simp only [hc, ↓reduceIte]

theorem foldl_max (k : ObjectKey) : ∀ (l : List ObjectRef) (m : Nat),
    m ≤ l.foldl (fun longest reference =>
      if objectKey reference == k then max longest reference.bytes else longest) m ∧
    ∀ r ∈ l, objectKey r = k → r.bytes ≤ l.foldl (fun longest reference =>
      if objectKey reference == k then max longest reference.bytes else longest) m
  | [], m => ⟨Nat.le_refl _, fun r hr => by simp at hr⟩
  | x :: l, m => by
    simp only [List.foldl_cons]
    have ih := foldl_max k l (if objectKey x == k then max m x.bytes else m)
    have step : m ≤ (if objectKey x == k then max m x.bytes else m) := by
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    refine ⟨Nat.le_trans step ih.1, fun r hr hrk => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · have : r.bytes ≤ (if objectKey r == k then max m r.bytes else m) := by
        simp only [hrk, beq_self_eq_true, ↓reduceIte]
        exact Nat.le_max_right _ _
      exact Nat.le_trans this ih.1
    · exact ih.2 r hr hrk

theorem le_assertedMax (asserted : List ObjectRef) (r : ObjectRef) (k : ObjectKey)
    (hr : r ∈ asserted) (hrk : objectKey r = k) : r.bytes ≤ DevBudget.assertedMax asserted k :=
  (foldl_max k asserted 0).2 r hr hrk

theorem recordView_le (D V : ObjectObservations) (k : ObjectKey)
    (hk : V k = .missing ∨ D k = V k ∨ D k = .missing)
    (present : V k ≠ .missing ∨ k.space = .blob) :
    (DevBudget.recordView D k).1 ≤ (DevBudget.recordView V k).1 ∧
      ∀ r ∈ (DevBudget.recordView D k).2, r ∈ (DevBudget.recordView V k).2 := by
  by_cases hb : k.space = .blob
  · simp [DevBudget.recordView, hb]
  · have hV : V k ≠ .missing := present.resolve_right hb
    rcases hk with hk | hk | hk
    · exact absurd hk hV
    · have e : DevBudget.recordView D k = DevBudget.recordView V k := by
        unfold DevBudget.recordView
        rw [hk]
      rw [e]
      exact ⟨Nat.le_refl _, fun r hr => hr⟩
    · have e : DevBudget.recordView D k = (0, []) := by
        unfold DevBudget.recordView
        simp [hb, hk]
      rw [e]
      exact ⟨Nat.zero_le _, fun r hr => by simp at hr⟩

/-- One key's source: the drain's guard term ≤ the analysis term (resident keys grow; an owned
drain blob is owned in the view, or its absent view key is charged its largest assertion). -/
theorem source_le (R R' : Std.HashSet ObjectKey)
    (hR : ∀ k, R.contains k = true → R'.contains k = true) (D V : ObjectObservations)
    (k : ObjectKey) (hk : V k = .missing ∨ D k = V k ∨ D k = .missing)
    (present : V k ≠ .missing ∨ k.space = .blob) (ownedF ownedA : Std.HashSet ObjectKey)
    (assertedV : List ObjectRef)
    (hown : ownedF.contains k = true →
      ∃ r ∈ assertedV, objectKey r = k ∧ DevBudget.storedLength D k = r.bytes)
    (hownA : ∀ r ∈ assertedV, objectKey r = k → DevBudget.storedLength V k = r.bytes →
      ownedA.contains k = true) :
    (if R'.contains k then 0 else DevBudget.ownedSource D ownedF k) ≤
      (if R.contains k then 0 else
        match V k with
        | .bytes _ => DevBudget.ownedSource V ownedA k
        | _ => if k.space == .blob then DevBudget.assertedMax assertedV k else 0) := by
  by_cases hr : R.contains k = true
  · simp [hR k hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    by_cases hr' : R'.contains k = true
    · simp [hr']
    · simp only [hr', Bool.false_eq_true, ↓reduceIte]
      unfold DevBudget.ownedSource
      rcases hD : D k with _ | _ | _ | b
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · dsimp only
        by_cases cond : (k.space == .blob && !ownedF.contains k) = true
        · simp [cond]
        · simp only [cond, Bool.false_eq_true, ↓reduceIte]
          have hlD : DevBudget.storedLength D k = b.size := by
            simp [DevBudget.storedLength, hD]
          rcases hk with hV | hV | hV
          · have hb : k.space = .blob := present.resolve_left (by rw [hV]; simp)
            have hof : ownedF.contains k = true := by
              cases h : ownedF.contains k <;> simp_all
            obtain ⟨r, hr, hrk, hl⟩ := hown hof
            have hmax := le_assertedMax assertedV r k hr hrk
            simp only [hV, hb, beq_self_eq_true, ↓reduceIte]
            omega
          · rw [hD] at hV
            rw [← hV]
            dsimp only
            by_cases hb : k.space = .blob
            · have hof : ownedF.contains k = true := by
                cases h : ownedF.contains k <;> simp_all
              obtain ⟨r, hr, hrk, hl⟩ := hown hof
              have hlV : DevBudget.storedLength V k = r.bytes := by
                simp only [DevBudget.storedLength, ← hV]
                omega
              have := hownA r hr hrk hlV
              simp [this]
            · simp [hb]
          · rw [hD] at hV
            cases hV

theorem dedup_reverse (L : List ObjectKey) :
    ((L.foldl Fvapi.Store.Cost.dedupStep ([], ∅)).1.reverse).Nodup ∧
      ∀ k, k ∈ (L.foldl Fvapi.Store.Cost.dedupStep ([], ∅)).1.reverse ↔ k ∈ L := by
  obtain ⟨h₁, h₂⟩ := FvapiProof.Store.CostInput.dedup_facts L [] ∅ List.nodup_nil
    (fun k => by simp)
  exact ⟨FvapiProof.Store.CostInput.nodup_reverse' h₁, fun k => by
    rw [List.mem_reverse, h₂ k]
    simp⟩

theorem asserted_sub (D V : ObjectObservations) (agree : Agree D V) (c : Value)
    (keysV : List ObjectKey) (hsub : ∀ k ∈ DevBudget.keysOver hash D c, k ∈ keysV)
    (present : ∀ k ∈ keysV, V k ≠ .missing ∨ k.space = .blob) :
    ∀ r ∈ references c ++
        ((DevBudget.keysOver hash D c).map (DevBudget.recordView D)).flatMap Prod.snd,
      r ∈ references c ++ (keysV.map (DevBudget.recordView V)).flatMap Prod.snd := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ hr
  · apply List.mem_append_right
    rw [List.mem_flatMap] at hr ⊢
    obtain ⟨x, hx, hr⟩ := hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, List.mem_map_of_mem (hsub k hk),
      (recordView_le D V k (agree k) (present k (hsub k hk))).2 r hr⟩

/-- Per command: the drain's guard charge for one admitted command ≤ its analysis charge, over
any drain observations agreeing with the admission view and a resident set that only grew. -/
theorem charged_le_admission (R R' : Std.HashSet ObjectKey)
    (hR : ∀ k, R.contains k = true → R'.contains k = true) (D V : ObjectObservations)
    (agree : Agree D V) (header c : Value) (a : Nat)
    (h : DevBudget.admissionBytes hash R V ⟨header, []⟩ c = some a) :
    DevBudget.chargedBytes hash R' D ⟨header, []⟩ [c] ≤ a := by
  unfold DevBudget.admissionBytes at h
  rcases hk : DevBudget.admissionKeys hash V c with _ | keysV
  · rw [hk] at h
    cases h
  rw [hk] at h
  simp only [bind, Option.bind, pure, Option.some.injEq] at h
  subst h
  obtain ⟨hsub, present, nodupV⟩ := admissionKeys_facts D V agree c keysV hk
  have nodupD : (DevBudget.keysOver hash D c).Nodup := by
    unfold DevBudget.keysOver
    exact FvapiProof.Store.CostGuard.eraseDups_nodup _
  obtain ⟨nodupF, memF⟩ := dedup_reverse (DevBudget.keysOver hash D c)
  have subF : ∀ k ∈ ((DevBudget.keysOver hash D c).foldl Fvapi.Store.Cost.dedupStep
      ([], ∅)).1.reverse, k ∈ keysV := fun k hk => hsub k ((memF k).mp hk)
  have hasserted := asserted_sub D V agree c keysV hsub present
  unfold DevBudget.chargedBytes DevBudget.commandCharge
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatten_cons, List.flatten_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [FvapiProof.Store.CostGuard.foldl_add, FvapiProof.Store.CostGuard.foldl_add]
  -- keys
  have hlen := List.Nodup.length_le_of_subset nodupF subF
  -- decoded copies
  have hdec : (((DevBudget.keysOver hash D c).map (DevBudget.recordView D)).map Prod.fst).sum ≤
      ((keysV.map (DevBudget.recordView V)).map Prod.fst).sum := by
    rw [List.map_map, List.map_map]
    refine Nat.le_trans (FvapiProof.Store.CostGuard.sum_map_le _ _ _ (fun k hk => ?_))
      (FvapiProof.Store.CostGuard.sum_le_of_subset _ _ _ nodupD hsub)
    exact (recordView_le D V k (agree k) (present k (hsub k hk))).1
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
    (Nat.add_le_add (Nat.le_refl _) ?_)) hdec) (Nat.mul_le_mul_left 128 hlen)
  refine Nat.le_trans (FvapiProof.Store.CostGuard.sum_map_le _ _ _ (fun k hk => ?_))
    (FvapiProof.Store.CostGuard.sum_le_of_subset _ _ _ nodupF subF)
  exact source_le R R' hR D V k (agree k) (present k (subF k hk)) _ _
    (references c ++ (keysV.map (DevBudget.recordView V)).flatMap Prod.snd)
    (fun hc => by
      rw [Std.HashSet.contains_ofList, List.contains_iff_mem, mem_ownedKeys] at hc
      obtain ⟨r, hr, hrk, _, hl⟩ := hc
      exact ⟨r, hasserted r hr, hrk, hl⟩)
    (fun r hr hrk hl => by
      rw [Std.HashSet.contains_ofList, List.contains_iff_mem, mem_ownedKeys]
      exact ⟨r, hr, hrk, subF k hk, hl⟩)

/-! ### Prefix decomposition: one batch's guard charge ≤ the sum of its commands' -/

def dedupKeys (L : List (List ObjectKey)) : List ObjectKey :=
  (L.flatten.foldl Fvapi.Store.Cost.dedupStep ([], ∅)).1.reverse

def assertedOf (hash : Hash) (D : ObjectObservations) (c : Value) : List ObjectRef :=
  references c ++ ((DevBudget.keysOver hash D c).map (DevBudget.recordView D)).flatMap Prod.snd

def ownedOf (hash : Hash) (D : ObjectObservations) (c : Value) : List ObjectKey :=
  DevBudget.ownedKeys D (DevBudget.keysOver hash D c) (assertedOf hash D c)

def decOf (hash : Hash) (D : ObjectObservations) (c : Value) : Nat :=
  (((DevBudget.keysOver hash D c).map (DevBudget.recordView D)).map Prod.fst).sum

def srcOf (R : Std.HashSet ObjectKey) (D : ObjectObservations) (owned : Std.HashSet ObjectKey)
    (k : ObjectKey) : Nat :=
  if R.contains k then 0 else DevBudget.ownedSource D owned k

/-- The batch owned-key set (`chargedBytes`' own expression). -/
def ownedSet (hash : Hash) (D : ObjectObservations) (cs : List Value) : Std.HashSet ObjectKey :=
  Std.HashSet.ofList ((cs.map (DevBudget.commandCharge hash D)).flatMap fun x => x.2.2)

theorem chargedBytes_eq (R : Std.HashSet ObjectKey) (D : ObjectObservations) (header : Value)
    (cs : List Value) :
    DevBudget.chargedBytes hash R D ⟨header, []⟩ cs =
      Fvapi.Store.DevBudget.valueBytes header +
        ((dedupKeys (cs.map (DevBudget.keysOver hash D))).map
          (srcOf R D (ownedSet hash D cs))).sum +
        (cs.map (decOf hash D)).sum + 128 * (dedupKeys
          (cs.map (DevBudget.keysOver hash D))).length := by
  unfold DevBudget.chargedBytes
  simp only [List.map_map, List.map_nil, List.sum_nil, Nat.add_zero]
  rw [FvapiProof.Store.CostGuard.foldl_add, Nat.zero_add]
  rfl

theorem ownedSource_mono (D : ObjectObservations) (owned owned' : Std.HashSet ObjectKey)
    (k : ObjectKey) (h : owned.contains k = true → owned'.contains k = true) :
    DevBudget.ownedSource D owned k ≤ DevBudget.ownedSource D owned' k := by
  unfold DevBudget.ownedSource
  split
  · by_cases hb : k.space = .blob
    · cases ho : owned.contains k with
      | true => simp [hb, h ho]
      | false => simp [hb]
    · simp [hb]
  · exact Nat.le_refl _

theorem double_count {α β : Type} [DecidableEq α] (g : α → Nat) (f : β → α → Nat)
    (keys : β → List α) :
    ∀ (cs : List β) (U : List α), U.Nodup →
      (∀ k ∈ U, ∃ c ∈ cs, k ∈ keys c ∧ g k ≤ f c k) →
      (U.map g).sum ≤ (cs.map fun c => ((keys c).map (f c)).sum).sum
  | [], U, _, hU => by
    cases U with
    | nil => simp
    | cons k _ =>
      obtain ⟨c, hc, _⟩ := hU k List.mem_cons_self
      simp at hc
  | c :: cs, U, hn, hU => by
    rw [FvapiProof.Store.CostGuard.sum_filter g
      (fun k => decide (k ∈ keys c ∧ g k ≤ f c k)) U, List.map_cons, List.sum_cons]
    have h₁ : ((U.filter fun k => decide (k ∈ keys c ∧ g k ≤ f c k)).map g).sum ≤
        ((keys c).map (f c)).sum := by
      refine Nat.le_trans (FvapiProof.Store.CostGuard.sum_map_le g (f c) _ (fun k hk => ?_))
        (FvapiProof.Store.CostGuard.sum_le_of_subset (f c) _ _ (List.Pairwise.filter _ hn)
          (fun k hk => ?_))
      · rw [List.mem_filter] at hk
        exact (of_decide_eq_true hk.2).2
      · rw [List.mem_filter] at hk
        exact (of_decide_eq_true hk.2).1
    have h₂ := double_count g f keys cs
      (U.filter fun k => !decide (k ∈ keys c ∧ g k ≤ f c k)) (List.Pairwise.filter _ hn)
      (fun k hk => by
        rw [List.mem_filter] at hk
        obtain ⟨c', hc', hk', hg⟩ := hU k hk.1
        rcases List.mem_cons.mp hc' with rfl | hc'
        · simp [hk', hg] at hk
        · exact ⟨c', hc', hk', hg⟩)
    omega

theorem sum_map_add4 {α : Type} (a b d e : α → Nat) : ∀ l : List α,
    (l.map fun x => a x + b x + d x + e x).sum =
      (l.map a).sum + (l.map b).sum + (l.map d).sum + (l.map e).sum
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_add4 a b d e l]
    omega

theorem sum_map_mul {α : Type} (n : Nat) (f : α → Nat) : ∀ l : List α,
    (l.map fun x => n * f x).sum = n * (l.map f).sum
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_mul n f l, Nat.mul_add]

theorem keysOver_nodup (D : ObjectObservations) (c : Value) :
    (DevBudget.keysOver hash D c).Nodup := by
  unfold DevBudget.keysOver
  exact FvapiProof.Store.CostGuard.eraseDups_nodup _

/-- A batch's guard charge ≤ the sum of its commands' single-command guard charges, given the
batch header's charge ≤ the sum of the commands' own frame headers. -/
theorem charged_le_sum (R : Std.HashSet ObjectKey) (D : ObjectObservations) (header : Value)
    (tickets : List (Value × Value))
    (hheader : Fvapi.Store.DevBudget.valueBytes header ≤
      (tickets.map fun t => Fvapi.Store.DevBudget.valueBytes t.1).sum) :
    DevBudget.chargedBytes hash R D ⟨header, []⟩ (tickets.map Prod.snd) ≤
      (tickets.map fun t => DevBudget.chargedBytes hash R D ⟨t.1, []⟩ [t.2]).sum := by
  rw [chargedBytes_eq]
  simp only [chargedBytes_eq]
  rw [sum_map_add4]
  obtain ⟨nodupU, memU⟩ := dedup_reverse ((tickets.map Prod.snd).map
    (DevBudget.keysOver hash D)).flatten
  have hdc := double_count (srcOf R D (ownedSet hash D (tickets.map Prod.snd)))
    (fun t => srcOf R D (ownedSet hash D [t.2])) (fun t => DevBudget.keysOver hash D t.2) tickets
    (dedupKeys ((tickets.map Prod.snd).map (DevBudget.keysOver hash D))) nodupU (fun k hk => by
      unfold dedupKeys at hk
      rw [memU k] at hk
      simp only [List.mem_flatten, List.mem_map, List.map_map] at hk
      obtain ⟨_, ⟨t, ht, rfl⟩, hkt⟩ := hk
      by_cases ho : (ownedSet hash D (tickets.map Prod.snd)).contains k = true
      · unfold ownedSet at ho
        rw [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap] at ho
        obtain ⟨x, hx, hko⟩ := ho
        rw [List.map_map] at hx
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hx
        have hko' : k ∈ ownedOf hash D t'.2 := hko
        obtain ⟨_, _, _, hk', _⟩ := (mem_ownedKeys _ _ _ _).mp hko'
        refine ⟨t', ht', hk', ?_⟩
        unfold srcOf
        split
        · exact Nat.le_refl _
        · apply ownedSource_mono
          intro _
          unfold ownedSet
          rw [Std.HashSet.contains_ofList, List.contains_iff_mem]
          simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          exact hko'
      · refine ⟨t, ht, hkt, ?_⟩
        unfold srcOf
        split
        · exact Nat.le_refl _
        · apply ownedSource_mono
          intro h
          exact absurd h ho)
  have hsub : (tickets.map fun t =>
      ((DevBudget.keysOver hash D t.2).map (srcOf R D (ownedSet hash D [t.2]))).sum).sum ≤
      (tickets.map fun t => ((dedupKeys ([t.2].map (DevBudget.keysOver hash D))).map
        (srcOf R D (ownedSet hash D [t.2]))).sum).sum :=
    FvapiProof.Store.CostGuard.sum_map_le _ _ tickets (fun t _ =>
      FvapiProof.Store.CostGuard.sum_le_of_subset _ _ _ (keysOver_nodup D t.2) (fun x hx => by
        unfold dedupKeys
        rw [(dedup_reverse _).2 x]
        simpa using hx))
  have hsrc := Nat.le_trans hdc hsub
  have hdec : (((tickets.map Prod.snd).map (decOf hash D))).sum =
      (tickets.map fun t => ([t.2].map (decOf hash D)).sum).sum := by
    simp only [List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Function.comp_def]
  have hlen : (dedupKeys ((tickets.map Prod.snd).map (DevBudget.keysOver hash D))).length ≤
      (tickets.map fun t => (dedupKeys ([t.2].map (DevBudget.keysOver hash D))).length).sum := by
    have h₁ := List.Nodup.length_le_of_subset nodupU (fun x hx => (memU x).mp hx)
    refine Nat.le_trans h₁ ?_
    rw [List.length_flatten, List.map_map, List.map_map]
    refine FvapiProof.Store.CostGuard.sum_map_le _ _ _ (fun t _ => ?_)
    refine List.Nodup.length_le_of_subset (keysOver_nodup D t.2) (fun x hx => ?_)
    unfold dedupKeys
    rw [(dedup_reverse _).2 x]
    simpa using hx
  have hmul := sum_map_mul 128
    (fun t : Value × Value => (dedupKeys ([t.2].map (DevBudget.keysOver hash D))).length) tickets
  omega

/-- C3b composition: a drain batch over admitted tickets — each certified at enqueue over its
admission view with retained charge `a`, the drain observations agreeing with every view, the
resident set only grown (premise: a predecessor's seal can drop a reached history node; C3c's
rule B discharges it behind a waiting ticket, `drain_charge_le_queue`, a head ticket needs
`hhead`), the batch header within the tickets' frame headers — charges at most Σ a. -/
theorem drain_charge_le (R' : Std.HashSet ObjectKey) (D : ObjectObservations) (header : Value)
    (tickets : List (Std.HashSet ObjectKey × ObjectObservations × Value × Value × Nat))
    (hadm : ∀ t ∈ tickets,
      DevBudget.admissionBytes hash t.1 t.2.1 ⟨t.2.2.1, []⟩ t.2.2.2.1 = some t.2.2.2.2)
    (hagree : ∀ t ∈ tickets, Agree D t.2.1)
    (hres : ∀ t ∈ tickets, ∀ k, t.1.contains k = true → R'.contains k = true)
    (hheader : Fvapi.Store.DevBudget.valueBytes header ≤
      (tickets.map fun t => Fvapi.Store.DevBudget.valueBytes t.2.2.1).sum) :
    DevBudget.chargedBytes hash R' D ⟨header, []⟩ (tickets.map fun t => t.2.2.2.1) ≤
      (tickets.map fun t => t.2.2.2.2).sum := by
  have h := charged_le_sum (hash := hash) R' D header (tickets.map fun t => (t.2.2.1, t.2.2.2.1))
    (by rw [List.map_map]; exact hheader)
  simp only [List.map_map] at h
  refine Nat.le_trans h (FvapiProof.Store.CostGuard.sum_map_le _ _ tickets (fun t ht => ?_))
  exact charged_le_admission t.1 R' (hres t ht) D t.2.1 (hagree t ht) t.2.2.1 t.2.2.2.1
    t.2.2.2.2 (hadm t ht)

/-! ### The drain prefix fits the active-batch limit -/

theorem fittingPrefix_le : ∀ (count bytes : Nat) (tickets : List PendingTicket),
    ((Fvapi.Store.fittingPrefix count bytes tickets).map PendingTicket.retained).sum ≤ bytes
  | _, _, [] => by simp [Fvapi.Store.fittingPrefix]
  | count, bytes, t :: rest => by
    unfold Fvapi.Store.fittingPrefix
    split
    · simp
    · rename_i h
      have ih := fittingPrefix_le (count - 1) (bytes - t.retained) rest
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The drain's FIFO prefix holds tickets whose retained charges sum within the limit; with
`drain_charge_le` (premises: admission per ticket, agreement, resident growth, header) the
drain's guard charge stays within `batch_retained_bytes` — no late refusal. -/
theorem drainPrefix_le (limits : Limits) (queue : QueueState) :
    ((drainPrefix limits queue).map PendingTicket.retained).sum ≤ limits.batchRetainedBytes := by
  unfold drainPrefix
  exact fittingPrefix_le _ _ _

#print axioms traverse_sub_adm
#print axioms visitList_sub_visitAdm
#print axioms admissionKeys_facts
#print axioms charged_le_admission
#print axioms charged_le_sum
#print axioms drain_charge_le
#print axioms drainPrefix_le

end FvapiProof.Store.AdmissionWalk
