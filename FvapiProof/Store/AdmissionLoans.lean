import FvapiProof.Store.AdmissionWalk

/-! E-A54 (2) binding (steward A61), up to one open exception: every key the drain's closure walk
reads carries an exact-length assertion among the root and the kind-free payload references of
the records it read (`walk_loans`), so the guard charge owns it (`ownedKeys`) — except the last
key of ANY failing walk. `CostAdmission.traverse_mismatch` shows a loan-free failure only for a
valid, uncached reference whose stored length differs from its assertion; a failing walk can end
on a key it read and cached earlier (a retained loan, owned there by the earlier assertion), so
narrowing the exception to E-A54 (2)'s no-copy/no-retained-loan case stays open. -/

namespace FvapiProof.Store.AdmissionLoans

open Fvapi.Json Fvapi.Store FvapiProof.Store.AdmissionWalk

variable {hash : Fvapi.Store.Hash}

/-! ### Decoder facts -/

theorem decodePayload_ok {e : Kind} {v p : Value} (h : decodePayload e v = .ok p) :
    p = field v "payload" := by
  unfold decodePayload at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · simp only [Except.ok.injEq] at h
              exact h.symm
            · cases h

theorem decodeRecord_ok {kind : Kind} {b : Bytes} {p : Value} (h : decodeRecord kind b = .ok p) :
    ∃ v, Fvapi.Json.decode b = .ok v ∧ p = field v "payload" := by
  unfold decodeRecord at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · exact ⟨v, hv, decodePayload_ok h⟩
    · cases h

theorem readObject_ok_len {hash : Hash} {a : ObjectRef} {b : Bytes} {v : ObjectValue}
    (h : readObject hash a (.bytes b) = .ok v) : b.size = a.bytes := by
  unfold readObject at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · rename_i hl
      exact Classical.byContradiction fun ne => hl ne

theorem readObject_record_ok {hash : Hash} {r : AnyRecordRef} {b : Bytes} {v : ObjectValue}
    (h : readObject hash (.record r) (.bytes b) = .ok v) :
    ∃ p, v = .record r.kind p ∧ decodeRecord r.kind b = .ok p := by
  unfold readObject at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hd : decodeRecord r.kind b with
        | error e => rw [hd] at h; cases h
        | ok p =>
          rw [hd] at h
          simp only [Except.map, Except.ok.injEq] at h
          exact ⟨p, h.symm, rfl⟩

theorem referencesMembers_filter (f : String × Value → Bool) : ∀ ms : List (String × Value),
    ∀ a ∈ referencesMembers (ms.filter f), a ∈ referencesMembers ms
  | [] => by simp [referencesMembers]
  | (key, value) :: ms => by
    intro a ha
    by_cases hf : f (key, value) = true
    · rw [List.filter_cons_of_pos hf] at ha
      simp only [referencesMembers] at ha ⊢
      rcases List.mem_append.mp ha with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (referencesMembers_filter f ms a h)
    · rw [List.filter_cons_of_neg hf] at ha
      simp only [referencesMembers]
      exact List.mem_append_right _ (referencesMembers_filter f ms a ha)

/-- A read record's typed edges are among its kind-free payload references (`recordView`). -/
theorem edges_in_view (D : ObjectObservations) (k : ObjectKey) (b : Bytes) (kind : Kind)
    (p : Value) (a : ObjectRef) (hk : k.space = .record) (hD : D k = .bytes b)
    (hdec : decodeRecord kind b = .ok p) (ha : a ∈ payloadEdges kind p) :
    a ∈ (DevBudget.recordView D k).2 := by
  obtain ⟨v, hv, rfl⟩ := decodeRecord_ok hdec
  unfold DevBudget.recordView
  simp only [hk, reduceCtorEq, ↓reduceIte, hD, hv]
  unfold payloadEdges at ha
  by_cases hg : kind = .generation
  · simp only [hg, ↓reduceIte] at ha
    generalize field v "payload" = q at ha ⊢
    cases q with
    | obj ms => exact List.mem_append_right _ (referencesMembers_filter _ ms a ha)
    | null => simp at ha
    | bool _ => simp at ha
    | int _ => simp at ha
    | str _ => simp at ha
    | arr _ => simp at ha
  · simp only [hg, ↓reduceIte] at ha
    exact List.mem_append_left _ ha

/-! ### The walk's loans are asserted -/

/-- The references a walk from `r0` over `D` asserts: its root + the payload references of
every record among its reads. -/
def walkAsserted (D : ObjectObservations) (r0 : ObjectRef) (reads : List ObjectKey) :
    List ObjectRef :=
  r0 :: reads.flatMap fun k => (DevBudget.recordView D k).2

def OwnedBy (D : ObjectObservations) (A : List ObjectRef) (k : ObjectKey) : Prop :=
  ∃ a ∈ A, objectKey a = k ∧ DevBudget.storedLength D k = a.bytes

theorem walkAsserted_mono (D : ObjectObservations) (r0 : ObjectRef) {xs ys : List ObjectKey}
    (h : ∀ k ∈ xs, k ∈ ys) : ∀ a ∈ walkAsserted D r0 xs, a ∈ walkAsserted D r0 ys := by
  intro a ha
  unfold walkAsserted at ha ⊢
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.mem_cons_self
  · rw [List.mem_flatMap] at ha
    obtain ⟨k, hk, ha⟩ := ha
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, h k hk, ha⟩)

theorem OwnedBy.mono {D : ObjectObservations} {A B : List ObjectRef} {k : ObjectKey}
    (h : OwnedBy D A k) (hAB : ∀ a ∈ A, a ∈ B) : OwnedBy D B k := by
  obtain ⟨a, ha, h₁, h₂⟩ := h
  exact ⟨a, hAB a ha, h₁, h₂⟩

theorem trav_miss_err_full (hash : Hash) (D : ObjectObservations) (fuel : Nat)
    (cache : ReadCache) (reference : ObjectRef) (rest : List VisitTask)
    (readsRev : List ObjectKey) (valid : reference.Valid)
    (hc : cached cache (objectKey reference) = none) (e : ReadError)
    (he : readObject hash reference (D (objectKey reference)) = .error e) :
    traverse hash D fuel cache (.enter reference :: rest) readsRev =
      (.error e, (objectKey reference :: readsRev).reverse) := by
  conv => lhs; unfold traverse
  simp [valid, hc, he]

/-- The drain walk keeps every read it already made. -/
theorem traverse_mono (hash : Hash) (D : ObjectObservations) (fuel : Nat) (cache : ReadCache)
    (tasks : List VisitTask) (readsRev : List ObjectKey) :
    ∀ k ∈ readsRev, k ∈ (traverse hash D fuel cache tasks readsRev).2 := by
  intro k hk
  match tasks with
  | [] =>
    rw [trav_nil]
    exact List.mem_reverse.mpr hk
  | .finish key :: rest =>
    rw [trav_finish]
    exact traverse_mono hash D fuel (blacken cache key) rest readsRev k hk
  | .enter reference :: rest =>
    by_cases valid : reference.Valid
    · rcases hc : cached cache (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (D (objectKey reference)) with err | value
        · rw [trav_miss_err _ _ _ _ _ _ _ valid hc err hr]
          exact List.mem_reverse.mpr (List.mem_cons_of_mem _ hk)
        · obtain ⟨b, hb⟩ := readObject_ok_bytes hr
          match hf : fuel with
          | 0 =>
            rw [trav_miss_zero _ _ _ _ _ _ valid hc value hr]
            exact List.mem_reverse.mpr (List.mem_cons_of_mem _ hk)
          | m + 1 =>
            rw [trav_miss_read _ _ _ _ _ _ valid hc value hr b hb m]
            exact traverse_mono hash D m _ _ _ k (List.mem_cons_of_mem _ hk)
      · rcases hr : readObject hash reference (.bytes entry.bytes) with err | value
        · rw [trav_hit_stop _ _ _ _ _ _ _ entry valid hc (.inl ⟨err, hr⟩)]
          exact List.mem_reverse.mpr hk
        · by_cases hg : entry.shade = .gray
          · rw [trav_hit_stop _ _ _ _ _ _ _ entry valid hc (.inr ⟨⟨value, hr⟩, hg⟩)]
            exact List.mem_reverse.mpr hk
          · rw [trav_hit_cont _ _ _ _ _ _ _ entry valid hc value hr hg]
            exact traverse_mono hash D fuel cache rest readsRev k hk
    · rw [trav_invalid _ _ _ _ _ _ _ valid]
      exact List.mem_reverse.mpr hk
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- Every key the walk reads is owned by an asserted reference, except the last key of a failing
walk (any error; `traverse_mismatch` covers only a valid, uncached length mismatch). -/
theorem walk_loans (hash : Hash) (D : ObjectObservations) (r0 : ObjectRef) (fuel : Nat)
    (cache : ReadCache) (tasks : List VisitTask) (readsRev : List ObjectKey)
    (htasks : ∀ a, VisitTask.enter a ∈ tasks → a ∈ walkAsserted D r0 readsRev)
    (hreads : ∀ k ∈ readsRev, OwnedBy D (walkAsserted D r0 readsRev) k) :
    ∀ k ∈ (traverse hash D fuel cache tasks readsRev).2,
      OwnedBy D (walkAsserted D r0 (traverse hash D fuel cache tasks readsRev).2) k ∨
        ((∃ e, (traverse hash D fuel cache tasks readsRev).1 = .error e) ∧
          (traverse hash D fuel cache tasks readsRev).2.getLast? = some k) := by
  have keep := traverse_mono hash D fuel cache tasks readsRev
  have lift : ∀ k ∈ readsRev, OwnedBy D
      (walkAsserted D r0 (traverse hash D fuel cache tasks readsRev).2) k :=
    fun k hk => (hreads k hk).mono (walkAsserted_mono D r0 keep)
  match tasks with
  | [] =>
    intro k hk
    rw [trav_nil, List.mem_reverse] at hk
    exact .inl (lift k hk)
  | .finish key :: rest =>
    rw [trav_finish] at lift ⊢
    exact walk_loans hash D r0 fuel (blacken cache key) rest readsRev
      (fun a ha => htasks a (List.mem_cons_of_mem _ ha)) hreads
  | .enter reference :: rest =>
    have hin := htasks reference List.mem_cons_self
    by_cases valid : reference.Valid
    · rcases hc : cached cache (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (D (objectKey reference)) with err | value
        · rw [trav_miss_err_full _ _ _ _ _ _ _ valid hc err hr] at lift ⊢
          intro k hk
          rcases List.mem_cons.mp (List.mem_reverse.mp hk) with rfl | hk
          · exact .inr ⟨⟨err, rfl⟩, by simp⟩
          · exact .inl (lift k hk)
        · obtain ⟨b, hb⟩ := readObject_ok_bytes hr
          have hlen := readObject_ok_len (hb ▸ hr)
          have own : ∀ R : List ObjectKey, (∀ x ∈ objectKey reference :: readsRev, x ∈ R) →
              OwnedBy D (walkAsserted D r0 R) (objectKey reference) := fun R hR =>
            ⟨reference, walkAsserted_mono D r0 (fun x hx => hR x (List.mem_cons_of_mem _ hx))
              reference hin, rfl, by simp [DevBudget.storedLength, hb, hlen]⟩
          match hf : fuel with
          | 0 =>
            rw [trav_miss_zero _ _ _ _ _ _ valid hc value hr] at lift ⊢
            intro k hk
            rcases List.mem_cons.mp (List.mem_reverse.mp hk) with rfl | hk
            · exact .inl (own _ (fun x hx => List.mem_reverse.mpr hx))
            · exact .inl (lift k hk)
          | m + 1 =>
            rw [trav_miss_read _ _ _ _ _ _ valid hc value hr b hb m]
            refine walk_loans hash D r0 m _ _ (objectKey reference :: readsRev) (fun a ha => ?_)
              (fun x hx => ?_)
            · rcases List.mem_append.mp ha with ha | ha
              · obtain ⟨a', ha', he⟩ := List.mem_map.mp ha
                cases he
                cases reference with
                | blob r =>
                  obtain ⟨_, _, rfl⟩ := readObject_blob_ok (hb ▸ hr)
                  simp [valueEdges] at ha'
                | record r =>
                  obtain ⟨p, rfl, hdec⟩ := readObject_record_ok (hb ▸ hr)
                  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
                    ⟨objectKey (.record r), List.mem_cons_self, ?_⟩)
                  exact edges_in_view D _ b r.kind p a rfl hb hdec ha'
              · rcases List.mem_cons.mp ha with he | ha
                · cases he
                · exact walkAsserted_mono D r0 (fun x hx => List.mem_cons_of_mem _ hx) a
                    (htasks a (List.mem_cons_of_mem _ ha))
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact own _ (fun y hy => hy)
              · exact (hreads x hx).mono (walkAsserted_mono D r0
                  (fun y hy => List.mem_cons_of_mem _ hy))
      · rcases hr : readObject hash reference (.bytes entry.bytes) with err | value
        · rw [trav_hit_stop _ _ _ _ _ _ _ entry valid hc (.inl ⟨err, hr⟩)] at lift ⊢
          intro k hk
          exact .inl (lift k (List.mem_reverse.mp hk))
        · by_cases hg : entry.shade = .gray
          · rw [trav_hit_stop _ _ _ _ _ _ _ entry valid hc (.inr ⟨⟨value, hr⟩, hg⟩)] at lift ⊢
            intro k hk
            exact .inl (lift k (List.mem_reverse.mp hk))
          · rw [trav_hit_cont _ _ _ _ _ _ _ entry valid hc value hr hg]
            exact walk_loans hash D r0 fuel cache rest readsRev
              (fun a ha => htasks a (List.mem_cons_of_mem _ ha)) hreads
    · rw [trav_invalid _ _ _ _ _ _ _ valid] at lift ⊢
      intro k hk
      exact .inl (lift k (List.mem_reverse.mp hk))
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- E-A54 (2) binding outside the failed-walk exception: a key a command's closure walk reads is
owned by the guard charge (`ownedKeys` over the command's asserted references) unless it is the
last key of a failing walk (`hlast` excludes that case; narrowing it stays open). -/
theorem loans_owned (D : ObjectObservations) (c : Value) (r0 : ObjectRef)
    (hr0 : r0 ∈ references c) (k : ObjectKey) (hk : k ∈ (visitList hash D [] [r0]).2)
    (hlast : ¬ ((∃ e, (visitList hash D [] [r0]).1 = .error e) ∧
      (visitList hash D [] [r0]).2.getLast? = some k)) :
    k ∈ DevBudget.ownedKeys D (DevBudget.keysOver hash D c)
      (references c ++ ((DevBudget.keysOver hash D c).map (DevBudget.recordView D)).flatMap
        Prod.snd) := by
  have sub : ∀ x ∈ (visitList hash D [] [r0]).2, x ∈ DevBudget.keysOver hash D c := by
    intro x hx
    unfold DevBudget.keysOver
    rw [List.mem_eraseDups, List.mem_flatMap]
    exact ⟨r0, hr0, hx⟩
  rcases walk_loans hash D r0 _ [] [.enter r0] [] (fun a ha => by
      simp only [List.mem_singleton, VisitTask.enter.injEq] at ha
      subst ha
      exact List.mem_cons_self) (fun x hx => by simp at hx) k hk with own | bad
  · obtain ⟨a, ha, hak, hl⟩ := own
    rw [mem_ownedKeys]
    refine ⟨a, ?_, hak, sub k hk, hl⟩
    unfold walkAsserted at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_append_left _ hr0
    · rw [List.mem_flatMap] at ha
      obtain ⟨x, hx, ha⟩ := ha
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_, List.mem_map_of_mem (sub x hx), ha⟩)
  · exact absurd bad hlast

#print axioms walk_loans
#print axioms loans_owned

end FvapiProof.Store.AdmissionLoans
