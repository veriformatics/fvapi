import FvapiProof.Store.CostInput

/-! E-A40 C3a: the legacy counter after the writer. `retained_agree`: when every key both data
hold carries the same bytes (`Agree`; `insertObject` never rewrites a present key) and the
resident view only grows (a drain may see a larger committed view), `DevBudget.retainedBytes` on
the post-writer data ≤ its pre-writer value + `growth` = 128 B per key absent from the pre key
list + the source bytes of each key not counted present pre + per command the decoded copies of
the keys that command did not observe present pre. The decoded condition is per command: in the
characterization's U2 row, command 2 reaches command 1's request-content record only through the
created audit (2,969 B of its 11,597 B growth). Keys counted present pre keep equal or smaller
charges, so no traversal monotonicity is needed. Native check:
`tests/store/model/post-writer-guard.py`. -/

open private Fvapi.Store.DevBudget.observedKeys Fvapi.Store.DevBudget.sourceBytes
  Fvapi.Store.DevBudget.decodedBytes from FvapiRef.Store.DevBudget

namespace FvapiProof.Store.CostGuard

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost FvapiProof.Store.CostInput

/-- Every key both data hold carries the same bytes. -/
def Agree (pre post : CandidateData) : Prop :=
  ∀ k b b', pre.observe k = .bytes b → post.observe k = .bytes b' → b = b'

/-- `data` holds bytes under `k`. -/
def stored (data : CandidateData) (k : ObjectKey) : Bool :=
  match data.observe k with
  | .bytes _ => true
  | _ => false

/-- What the post-writer counter may add over the pre-writer one (`retained_agree`). -/
def growth (pre post : CandidateData) (commands : List Value) : Nat :=
  128 * ((inputKeys post commands).filter fun k => !(inputKeys pre commands).contains k).length +
    (((inputKeys post commands).filter fun k =>
      !((inputKeys pre commands).contains k && stored pre k)).map
        (Fvapi.Store.DevBudget.sourceBytes post)).sum +
    (commands.map fun c =>
      (((Fvapi.Store.DevBudget.observedKeys sha256 post c).filter fun k =>
        !((Fvapi.Store.DevBudget.observedKeys sha256 pre c).contains k && stored pre k)).map
          (Fvapi.Store.DevBudget.decodedBytes post)).sum).sum

/-! ### Lists -/

theorem foldl_add {α : Type} (g : α → Nat) : ∀ (l : List α) (t : Nat),
    l.foldl (fun total a => total + g a) t = t + (l.map g).sum
  | [], t => by simp
  | a :: l, t => by
    rw [List.foldl_cons, foldl_add g l (t + g a), List.map_cons, List.sum_cons]
    omega

theorem sum_filter {α : Type} (f : α → Nat) (p : α → Bool) : ∀ l : List α,
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun a => !p a).map f).sum
  | [] => rfl
  | a :: l => by
    have ih := sum_filter f p l
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h])]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_pos (by simpa using h)]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem length_filter {α : Type} (p : α → Bool) : ∀ l : List α,
    l.length = (l.filter p).length + (l.filter fun a => !p a).length
  | [] => rfl
  | a :: l => by
    have ih := length_filter p l
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h])]
      simp only [List.length_cons]
      omega
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_pos (by simpa using h)]
      simp only [List.length_cons]
      omega

theorem sum_map_le {α : Type} (f g : α → Nat) : ∀ l : List α, (∀ a ∈ l, f a ≤ g a) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have h₁ := h a List.mem_cons_self
    have h₂ := sum_map_le f g l (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_le_add {α : Type} (f g h : α → Nat) : ∀ l : List α,
    (∀ a ∈ l, f a ≤ g a + h a) → (l.map f).sum ≤ (l.map g).sum + (l.map h).sum
  | [], _ => Nat.le_refl _
  | a :: l, hl => by
    have h₁ := hl a List.mem_cons_self
    have h₂ := sum_le_add f g h l (fun x hx => hl x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A duplicate-free list whose members all occur in `m` sums to at most `m`'s sum. -/
theorem sum_le_of_subset {α : Type} (f : α → Nat) : ∀ (l m : List α),
    l.Nodup → (∀ x ∈ l, x ∈ m) → (l.map f).sum ≤ (m.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hn, hs => by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (hs a List.mem_cons_self)
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    have ih := sum_le_of_subset f l (s ++ t) hl (fun x hx => by
      have hx' := hs x (List.mem_cons_of_mem a hx)
      have hne : x ≠ a := fun e => ha (e ▸ hx)
      rw [List.mem_append, List.mem_cons] at hx'
      rw [List.mem_append]
      rcases hx' with h | h | h
      · exact .inl h
      · exact absurd h hne
      · exact .inr h)
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append_nat] at ih ⊢
    omega

theorem eraseDups_nodup : ∀ l : List ObjectKey, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_, eraseDups_nodup (l.filter fun b => !b == a)⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Split-and-compare: the members of `after` satisfying `p` cost at most their `before` cost
(`after` duplicate-free, each such member in `before`), the rest at most `g`. -/
theorem split_le {α : Type} (f f' g : α → Nat) (p : α → Bool) (before after : List α)
    (hn : after.Nodup) (hsub : ∀ a ∈ after, p a = true → a ∈ before)
    (hp : ∀ a ∈ after, p a = true → f' a ≤ f a) (hq : ∀ a ∈ after, f' a ≤ g a) :
    (after.map f').sum ≤ (before.map f).sum + ((after.filter fun a => !p a).map g).sum := by
  rw [sum_filter f' p after]
  have h₁ : ((after.filter p).map f').sum ≤ ((after.filter p).map f).sum :=
    sum_map_le f' f _ (fun a ha => by
      rw [List.mem_filter] at ha
      exact hp a ha.1 ha.2)
  have h₂ : ((after.filter p).map f).sum ≤ (before.map f).sum :=
    sum_le_of_subset f _ _ (List.Pairwise.filter p hn) (fun a ha => by
      rw [List.mem_filter] at ha
      exact hsub a ha.1 ha.2)
  have h₃ : ((after.filter fun a => !p a).map f').sum ≤
      ((after.filter fun a => !p a).map g).sum :=
    sum_map_le f' g _ (fun a ha => by
      rw [List.mem_filter] at ha
      exact hq a ha.1)
  omega

/-! ### Per key -/

theorem observe_bytes {pre post : CandidateData} (hag : Agree pre post) {k : ObjectKey}
    (hk : stored pre k = true) :
    (∃ b, post.observe k = .bytes b ∧ pre.observe k = .bytes b) ∨
      ∀ b, post.observe k ≠ .bytes b := by
  unfold stored at hk
  split at hk
  · rename_i b hpre
    by_cases hp : ∃ b', post.observe k = .bytes b'
    · obtain ⟨b', hb'⟩ := hp
      exact .inl ⟨b', hb', by rw [hpre, hag k b b' hpre hb']⟩
    · exact .inr fun b' e => hp ⟨b', e⟩
  · simp at hk

theorem source_le {pre post : CandidateData} (hag : Agree pre post) {k : ObjectKey}
    (hk : stored pre k = true) :
    Fvapi.Store.DevBudget.sourceBytes post k ≤ Fvapi.Store.DevBudget.sourceBytes pre k := by
  rcases observe_bytes hag hk with ⟨b, hpost, hpre⟩ | hne
  · simp only [Fvapi.Store.DevBudget.sourceBytes, hpost, hpre, Nat.le_refl]
  · unfold Fvapi.Store.DevBudget.sourceBytes
    split
    · rename_i b h
      exact absurd h (hne b)
    · exact Nat.zero_le _

theorem decoded_le {pre post : CandidateData} (hag : Agree pre post) {k : ObjectKey}
    (hk : stored pre k = true) :
    Fvapi.Store.DevBudget.decodedBytes post k ≤ Fvapi.Store.DevBudget.decodedBytes pre k := by
  rcases observe_bytes hag hk with ⟨b, hpost, hpre⟩ | hne
  · simp only [Fvapi.Store.DevBudget.decodedBytes, hpost, hpre, Nat.le_refl]
  · unfold Fvapi.Store.DevBudget.decodedBytes
    split
    · exact Nat.zero_le _
    · split
      · rename_i b h
        exact absurd h (hne b)
      · exact Nat.zero_le _

theorem resident_mono {selected selected' : List ObjectKey}
    (hsel : ∀ k ∈ selected, k ∈ selected') {k : ObjectKey}
    (h : (Std.HashSet.ofList selected').contains k = false) :
    (Std.HashSet.ofList selected).contains k = false := by
  rw [Std.HashSet.contains_ofList] at h ⊢
  cases hc : selected.contains k
  · rfl
  · rw [List.contains_iff_mem.mpr (hsel k (List.contains_iff_mem.mp hc))] at h
    exact absurd h (by decide)

theorem observedKeys_nodup (data : CandidateData) (c : Value) :
    (Fvapi.Store.DevBudget.observedKeys sha256 data c).Nodup := by
  unfold Fvapi.Store.DevBudget.observedKeys
  exact eraseDups_nodup _

/-! ### The three parts of the counter -/

theorem sources_le (selected selected' : List ObjectKey)
    (hsel : ∀ k ∈ selected, k ∈ selected') {pre post : CandidateData} (hag : Agree pre post)
    (commands : List Value) :
    (inputKeys post commands).foldl (fun total key => total +
      if (Std.HashSet.ofList selected').contains key then 0
      else Fvapi.Store.DevBudget.sourceBytes post key) 0 ≤
    (inputKeys pre commands).foldl (fun total key => total +
      if (Std.HashSet.ofList selected).contains key then 0
      else Fvapi.Store.DevBudget.sourceBytes pre key) 0 +
    (((inputKeys post commands).filter fun k =>
      !((inputKeys pre commands).contains k && stored pre k)).map
        (Fvapi.Store.DevBudget.sourceBytes post)).sum := by
  rw [foldl_add, foldl_add, Nat.zero_add, Nat.zero_add]
  refine split_le _ _ _ (fun k => (inputKeys pre commands).contains k && stored pre k) _ _
    (inputKeys_nodup post commands) (fun a _ hp => ?_) (fun a _ hp => ?_) (fun a _ => ?_)
  · rw [Bool.and_eq_true] at hp
    exact List.contains_iff_mem.mp hp.1
  · rw [Bool.and_eq_true] at hp
    cases hr : (Std.HashSet.ofList selected').contains a
    · simp only [resident_mono hsel hr, Bool.false_eq_true, ↓reduceIte]
      exact source_le hag hp.2
    · simp only [↓reduceIte]
      exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem keys_le (before after : List ObjectKey) (hn : after.Nodup) :
    after.length ≤ before.length + (after.filter fun k => !before.contains k).length := by
  have h := length_filter (fun k => before.contains k) after
  have hs := List.Nodup.length_le_of_subset (List.Pairwise.filter
    (fun k => before.contains k) hn) (fun a ha => by
      rw [List.mem_filter] at ha
      exact List.contains_iff_mem.mp ha.2)
  omega

theorem decoded_split {pre post : CandidateData} (hag : Agree pre post) (c : Value) :
    ((Fvapi.Store.DevBudget.observedKeys sha256 post c).map
      (Fvapi.Store.DevBudget.decodedBytes post)).sum ≤
    ((Fvapi.Store.DevBudget.observedKeys sha256 pre c).map
      (Fvapi.Store.DevBudget.decodedBytes pre)).sum +
    (((Fvapi.Store.DevBudget.observedKeys sha256 post c).filter fun k =>
      !((Fvapi.Store.DevBudget.observedKeys sha256 pre c).contains k && stored pre k)).map
        (Fvapi.Store.DevBudget.decodedBytes post)).sum :=
  split_le _ _ _ (fun k => (Fvapi.Store.DevBudget.observedKeys sha256 pre c).contains k &&
      stored pre k) _ _ (observedKeys_nodup post c)
    (fun _ _ hp => List.contains_iff_mem.mp (Bool.and_eq_true _ _ ▸ hp).1)
    (fun _ _ hp => decoded_le hag (Bool.and_eq_true _ _ ▸ hp).2) (fun _ _ => Nat.le_refl _)

theorem decoded_le_all {pre post : CandidateData} (hag : Agree pre post)
    (commands : List Value) :
    legacyDecoded post commands ≤ legacyDecoded pre commands +
      (commands.map fun c =>
        (((Fvapi.Store.DevBudget.observedKeys sha256 post c).filter fun k =>
          !((Fvapi.Store.DevBudget.observedKeys sha256 pre c).contains k && stored pre k)).map
            (Fvapi.Store.DevBudget.decodedBytes post)).sum).sum := by
  simp only [legacyDecoded, List.map_map]
  exact sum_le_add _ _ _ commands (fun c _ => decoded_split hag c)

/-- C3a: the post-writer legacy charge ≤ the pre-writer one + `growth`. -/
theorem retained_agree (selected selected' : List ObjectKey)
    (hsel : ∀ k ∈ selected, k ∈ selected') (pre post : CandidateData) (hag : Agree pre post)
    (header : Value) (commands : List Value) :
    DevBudget.retainedBytes sha256 selected' post ⟨header, []⟩ commands ≤
      DevBudget.retainedBytes sha256 selected pre ⟨header, []⟩ commands + growth pre post
        commands := by
  rw [retainedBytes_eq, retainedBytes_eq]
  have h₁ := sources_le selected selected' hsel hag commands
  have h₂ := keys_le (inputKeys pre commands) (inputKeys post commands)
    (inputKeys_nodup post commands)
  have h₃ := decoded_le_all hag commands
  simp only [growth]
  omega

#print axioms retained_agree
#print axioms eraseDups_nodup

end FvapiProof.Store.CostGuard
