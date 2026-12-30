import FvapiRef.Store.CostRegion

/-! E-A40 v2.1 C4: `regionPeak` = consultant-47's displayed formula (T2), recovers v1 (T3), never
exceeds the cumulative charge (T4), is monotone (T5), and bounds every live-fresh point of a run
whose children keep their (r, p) at every exit (T6), stopped runs (T7) and nesting (T8) included.
Retained reachability enters as the premise `e ≤ r`: C1 supplies it per region as compiled-IR
evidence + the runtime's release rule (`.claude/rules/c1-roots.md`), never as a Lean proof, and
keeps the cumulative default where no release is justified (`program` = HOLD); the run model
counts no allocations, so `cumulative` stays arithmetic. -/
namespace FvapiProof.Store.CostRegion

open Fvapi.Store.Cost

/-! Spec side: consultant-47 § C4 transcribed without the fold. -/

def ownSum : List RegionEvent → Nat
  | [] => 0
  | .own a :: rest => a + ownSum rest
  | .child .. :: rest => ownSum rest

def retainedSum : List RegionEvent → Nat
  | [] => 0
  | .own _ :: rest => retainedSum rest
  | .child _ r _ :: rest => r + retainedSum rest

def cumulativeSum : List RegionEvent → Nat
  | [] => 0
  | .own _ :: rest => cumulativeSum rest
  | .child c _ _ :: rest => c + cumulativeSum rest

/-- Per child i in order: O_before_i + Σ_{j<i} r_j + p_i; `before` = the events preceding it. -/
def childTerms : List RegionEvent → List RegionEvent → List Nat
  | _, [] => []
  | before, .own a :: rest => childTerms (before ++ [.own a]) rest
  | before, .child c r p :: rest =>
    (ownSum before + retainedSum before + p) :: childTerms (before ++ [.child c r p]) rest

def maxList : List Nat → Nat
  | [] => 0
  | x :: rest => max x (maxList rest)

/-- P = max (O_total + Σ_i r_i) (max_i (O_before_i + Σ_{j<i} r_j + p_i)), empty max 0. -/
def displayedPeak (events : List RegionEvent) : Nat :=
  max (ownSum events + retainedSum events) (maxList (childTerms [] events))

theorem ownSum_append (xs ys : List RegionEvent) :
    ownSum (xs ++ ys) = ownSum xs + ownSum ys := by
  induction xs with
  | nil => simp [ownSum]
  | cons e rest ih => cases e <;> simp only [List.cons_append, ownSum, ih] <;> omega

theorem retainedSum_append (xs ys : List RegionEvent) :
    retainedSum (xs ++ ys) = retainedSum xs + retainedSum ys := by
  induction xs with
  | nil => simp [retainedSum]
  | cons e rest ih => cases e <;> simp only [List.cons_append, retainedSum, ih] <;> omega

theorem cumulativeSum_append (xs ys : List RegionEvent) :
    cumulativeSum (xs ++ ys) = cumulativeSum xs + cumulativeSum ys := by
  induction xs with
  | nil => simp [cumulativeSum]
  | cons e rest ih => cases e <;> simp only [List.cons_append, cumulativeSum, ih] <;> omega

theorem fold_held (s : RegionCharge) (es : List RegionEvent) :
    (es.foldl RegionCharge.step s).held = s.held + ownSum es + retainedSum es := by
  induction es generalizing s with
  | nil => simp [ownSum, retainedSum]
  | cons e rest ih =>
    rw [List.foldl_cons, ih]
    cases e <;> simp only [RegionCharge.step, ownSum, retainedSum] <;> omega

theorem fold_cumulative (s : RegionCharge) (es : List RegionEvent) :
    (es.foldl RegionCharge.step s).cumulative = s.cumulative + ownSum es + cumulativeSum es := by
  induction es generalizing s with
  | nil => simp [ownSum, cumulativeSum]
  | cons e rest ih =>
    rw [List.foldl_cons, ih]
    cases e <;> simp only [RegionCharge.step, ownSum, cumulativeSum] <;> omega

/-- T1. -/
theorem regionFold_held (es : List RegionEvent) :
    (regionFold es).held = ownSum es + retainedSum es := by
  have h : (regionFold es).held = 0 + ownSum es + retainedSum es := fold_held ⟨0, 0, 0⟩ es
  omega

/-- T1. -/
theorem regionFold_cumulative (es : List RegionEvent) :
    (regionFold es).cumulative = ownSum es + cumulativeSum es := by
  have h : (regionFold es).cumulative = 0 + ownSum es + cumulativeSum es :=
    fold_cumulative ⟨0, 0, 0⟩ es
  omega

theorem fold_peak (s : RegionCharge) (before es : List RegionEvent)
    (hs : s.held = ownSum before + retainedSum before) :
    max (es.foldl RegionCharge.step s).peak (es.foldl RegionCharge.step s).held =
      max s.peak (max (ownSum (before ++ es) + retainedSum (before ++ es))
        (maxList (childTerms before es))) := by
  induction es generalizing s before with
  | nil =>
    simp only [List.foldl_nil, List.append_nil, childTerms, maxList]
    omega
  | cons e rest ih =>
    rw [List.foldl_cons]
    cases e with
    | own a =>
      rw [ih (s.step (.own a)) (before ++ [.own a]) (by
        simp only [RegionCharge.step, ownSum_append, retainedSum_append, ownSum, retainedSum]
        omega)]
      simp only [RegionCharge.step, childTerms, List.append_assoc, List.singleton_append,
        ownSum_append, retainedSum_append, ownSum, retainedSum]
      omega
    | child c r p =>
      rw [ih (s.step (.child c r p)) (before ++ [.child c r p]) (by
        simp only [RegionCharge.step, ownSum_append, retainedSum_append, ownSum, retainedSum]
        omega)]
      simp only [RegionCharge.step, childTerms, maxList, List.append_assoc,
        List.singleton_append, ownSum_append, retainedSum_append, ownSum, retainedSum]
      omega

/-- T2: the fold = consultant-47's displayed formula. -/
theorem regionPeak_displayed (es : List RegionEvent) : regionPeak es = displayedPeak es := by
  have h := fold_peak ⟨0, 0, 0⟩ [] es (by simp [ownSum, retainedSum])
  simp only [List.nil_append] at h
  unfold regionPeak regionFold displayedPeak
  rw [h]
  show max 0 _ = _
  omega

theorem maxList_le {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) : maxList xs ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le b
  | cons x rest ih =>
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have hr := ih fun y hy => h y (List.mem_cons.mpr (Or.inr hy))
    simp only [maxList]
    omega

theorem retainedSum_le (es : List RegionEvent)
    (hc : ∀ c r p, RegionEvent.child c r p ∈ es → r ≤ c ∧ p ≤ c) :
    retainedSum es ≤ cumulativeSum es := by
  induction es with
  | nil => simp [retainedSum, cumulativeSum]
  | cons e rest ih =>
    have tail := ih fun c r p hm => hc c r p (List.mem_cons.mpr (Or.inr hm))
    cases e with
    | own _ => simpa [retainedSum, cumulativeSum] using tail
    | child c r p =>
      have := hc c r p (List.mem_cons.mpr (Or.inl rfl))
      simp only [retainedSum, cumulativeSum]
      omega

theorem retainedSum_eq (es : List RegionEvent)
    (hc : ∀ c r p, RegionEvent.child c r p ∈ es → r = c ∧ p = c) :
    retainedSum es = cumulativeSum es := by
  induction es with
  | nil => simp [retainedSum, cumulativeSum]
  | cons e rest ih =>
    have tail := ih fun c r p hm => hc c r p (List.mem_cons.mpr (Or.inr hm))
    cases e with
    | own _ => simpa [retainedSum, cumulativeSum] using tail
    | child c r p =>
      have := hc c r p (List.mem_cons.mpr (Or.inl rfl))
      simp only [retainedSum, cumulativeSum]
      omega

theorem childTerms_le (before es : List RegionEvent)
    (hb : retainedSum before ≤ cumulativeSum before)
    (hc : ∀ c r p, RegionEvent.child c r p ∈ es → r ≤ c ∧ p ≤ c) :
    ∀ x ∈ childTerms before es, x ≤ ownSum (before ++ es) + cumulativeSum (before ++ es) := by
  induction es generalizing before with
  | nil =>
    intro x hx
    simp [childTerms] at hx
  | cons e rest ih =>
    have tail := fun before' (hb' : retainedSum before' ≤ cumulativeSum before') =>
      ih before' hb' fun c r p hm => hc c r p (List.mem_cons.mpr (Or.inr hm))
    cases e with
    | own a =>
      intro x hx
      simp only [childTerms] at hx
      have := tail (before ++ [.own a]) (by
        simp only [retainedSum_append, cumulativeSum_append, retainedSum, cumulativeSum]
        omega) x hx
      simpa only [List.append_assoc, List.singleton_append] using this
    | child c r p =>
      intro x hx
      have hcp := hc c r p (List.mem_cons.mpr (Or.inl rfl))
      simp only [childTerms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp only [ownSum_append, cumulativeSum_append, ownSum, cumulativeSum]
        omega
      · have := tail (before ++ [.child c r p]) (by
          simp only [retainedSum_append, cumulativeSum_append, retainedSum, cumulativeSum]
          omega) x hx
        simpa only [List.append_assoc, List.singleton_append] using this

/-- T4: with every child's r, p ≤ c, the fold never exceeds the v1 cumulative charge. -/
theorem regionPeak_le_cumulative (es : List RegionEvent)
    (hc : ∀ c r p, RegionEvent.child c r p ∈ es → r ≤ c ∧ p ≤ c) :
    regionPeak es ≤ (regionFold es).cumulative := by
  rw [regionPeak_displayed, regionFold_cumulative]
  have hr := retainedSum_le es hc
  have hm := maxList_le (childTerms_le [] es (by simp [retainedSum, cumulativeSum]) hc)
  simp only [List.nil_append] at hm
  unfold displayedPeak
  omega

/-- T3: c = r = p for every child recovers v1 (O_total + Σ c). -/
theorem regionPeak_v1 (es : List RegionEvent)
    (hc : ∀ c r p, RegionEvent.child c r p ∈ es → r = c ∧ p = c) :
    regionPeak es = (regionFold es).cumulative := by
  have le := regionPeak_le_cumulative es fun c r p hm => by
    have := hc c r p hm
    omega
  have held : (regionFold es).held ≤ regionPeak es := by
    unfold regionPeak
    exact Nat.le_max_right _ _
  rw [regionFold_held, retainedSum_eq es hc] at held
  rw [regionFold_cumulative] at le ⊢
  omega

/-- Same constructor, every component ≤. -/
def EventLE : RegionEvent → RegionEvent → Prop
  | .own a, .own b => a ≤ b
  | .own _, .child .. => False
  | .child .., .own _ => False
  | .child c r p, .child c' r' p' => c ≤ c' ∧ r ≤ r' ∧ p ≤ p'

def EventsLE : List RegionEvent → List RegionEvent → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | e :: es, e' :: es' => EventLE e e' ∧ EventsLE es es'

/-- Componentwise ≤ of two fold states. -/
def ChargeLE (s s' : RegionCharge) : Prop :=
  s.cumulative ≤ s'.cumulative ∧ s.held ≤ s'.held ∧ s.peak ≤ s'.peak

theorem step_mono {s s' : RegionCharge} {e e' : RegionEvent} (hs : ChargeLE s s')
    (he : EventLE e e') : ChargeLE (s.step e) (s'.step e') := by
  unfold ChargeLE at hs ⊢
  cases e <;> cases e' <;> simp only [EventLE] at he <;> simp only [RegionCharge.step] <;> omega

theorem fold_mono (s s' : RegionCharge) (es es' : List RegionEvent) (hs : ChargeLE s s')
    (he : EventsLE es es') :
    ChargeLE (es.foldl RegionCharge.step s) (es'.foldl RegionCharge.step s') := by
  induction es generalizing s s' es' with
  | nil =>
    cases es' with
    | nil => exact hs
    | cons => simp only [EventsLE] at he
  | cons e rest ih =>
    cases es' with
    | nil => simp only [EventsLE] at he
    | cons e' rest' =>
      simp only [EventsLE] at he
      simp only [List.foldl_cons]
      exact ih _ _ _ (step_mono hs he.1) he.2

/-- T5: componentwise larger events (same shape) give a larger fold. -/
theorem regionFold_mono {es es' : List RegionEvent} (he : EventsLE es es') :
    (regionFold es).cumulative ≤ (regionFold es').cumulative ∧
      (regionFold es).held ≤ (regionFold es').held ∧ regionPeak es ≤ regionPeak es' := by
  have h := fold_mono ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ es es' (by unfold ChargeLE; omega) he
  unfold ChargeLE at h
  unfold regionPeak regionFold
  omega

theorem fold_ge (s : RegionCharge) (es : List RegionEvent) :
    s.held ≤ (es.foldl RegionCharge.step s).held ∧
      s.peak ≤ (es.foldl RegionCharge.step s).peak := by
  induction es generalizing s with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons e rest ih =>
    have h := ih (s.step e)
    rw [List.foldl_cons]
    cases e <;> simp only [RegionCharge.step] at h ⊢ <;> omega

/-! Run model: what a region execution holds live, step by step. -/

/-- One run step: an own allocation, or a child's live-fresh points (reached up to any exit,
normal or error) and its exit retention. -/
inductive RegionRun where
  | own (bytes : Nat)
  | child (points : List Nat) (exit : Nat)

/-- Live fresh bytes at each point of a run, from `held` at entry (keep-until-exit). -/
def runPoints : Nat → List RegionRun → List Nat
  | _, [] => []
  | held, .own a :: rest => (held + a) :: runPoints (held + a) rest
  | held, .child xs e :: rest => xs.map (held + ·) ++ runPoints (held + e) rest

/-- Live fresh bytes after the last run step. -/
def runHeld : Nat → List RegionRun → Nat
  | held, [] => held
  | held, .own a :: rest => runHeld (held + a) rest
  | held, .child _ e :: rest => runHeld (held + e) rest

/-- A run step within its event: own bytes ≤ the charge; a child's every point ≤ p and its exit
retention ≤ r (retained reachability = this premise; C1 evidences it per region, never by a
Lean proof). -/
def Fits : RegionRun → RegionEvent → Prop
  | .own a, .own b => a ≤ b
  | .own _, .child .. => False
  | .child .., .own _ => False
  | .child xs e, .child _ r p => (∀ x ∈ xs, x ≤ p) ∧ e ≤ r

def FitsAll : List RegionRun → List RegionEvent → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | run :: runs, e :: es => Fits run e ∧ FitsAll runs es

theorem run_le (s : RegionCharge) (held : Nat) (runs : List RegionRun) (es : List RegionEvent)
    (hh : held ≤ s.held) (fits : FitsAll runs es) :
    (∀ x ∈ runPoints held runs,
        x ≤ max (es.foldl RegionCharge.step s).peak (es.foldl RegionCharge.step s).held) ∧
      runHeld held runs ≤ (es.foldl RegionCharge.step s).held := by
  induction runs generalizing s held es with
  | nil =>
    cases es with
    | nil =>
      refine ⟨fun x hx => ?_, hh⟩
      simp [runPoints] at hx
    | cons => simp only [FitsAll] at fits
  | cons run rest ih =>
    cases es with
    | nil => simp only [FitsAll] at fits
    | cons e erest =>
      simp only [FitsAll] at fits
      obtain ⟨fit, fits⟩ := fits
      cases run with
      | own a =>
        cases e with
        | child => simp only [Fits] at fit
        | own b =>
          simp only [Fits] at fit
          have ih' := ih (s.step (.own b)) (held + a) erest
            (by simp only [RegionCharge.step]; omega) fits
          have ge := fold_ge (s.step (.own b)) erest
          simp only [List.foldl_cons, runPoints, runHeld]
          refine ⟨fun x hx => ?_, ih'.2⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · simp only [RegionCharge.step] at ge ⊢
            omega
          · exact ih'.1 x hx
      | child xs ex =>
        cases e with
        | own => simp only [Fits] at fit
        | child c r p =>
          simp only [Fits] at fit
          obtain ⟨hxs, hex⟩ := fit
          have ih' := ih (s.step (.child c r p)) (held + ex) erest
            (by simp only [RegionCharge.step]; omega) fits
          have ge := fold_ge (s.step (.child c r p)) erest
          simp only [List.foldl_cons, runPoints, runHeld]
          refine ⟨fun x hx => ?_, ih'.2⟩
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx
            have hyx' : held + y = x := hyx
            have := hxs y hy
            simp only [RegionCharge.step] at ge ⊢
            omega
          · exact ih'.1 x hx

/-- T6 (composition invariant): every live-fresh point ≤ the peak; the exit holds ≤ `held`. -/
theorem regionRun_le (runs : List RegionRun) (es : List RegionEvent) (fits : FitsAll runs es) :
    (∀ x ∈ runPoints 0 runs, x ≤ regionPeak es) ∧ runHeld 0 runs ≤ (regionFold es).held :=
  run_le ⟨0, 0, 0⟩ 0 runs es (Nat.le_refl 0) fits

/-- T7: later events only raise the peak + the held bytes. -/
theorem regionPeak_append (es fs : List RegionEvent) :
    regionPeak es ≤ regionPeak (es ++ fs) ∧
      (regionFold es).held ≤ (regionFold (es ++ fs)).held := by
  have ge := fold_ge (es.foldl RegionCharge.step ⟨0, 0, 0⟩) fs
  unfold regionPeak regionFold
  rw [List.foldl_append]
  omega

/-- T7: a run that stopped after the events `es` (inside the last child, under the same
premise) stays within the peak of any continuation `es ++ fs`. -/
theorem regionRun_prefix_le (runs : List RegionRun) (es fs : List RegionEvent)
    (fits : FitsAll runs es) :
    (∀ x ∈ runPoints 0 runs, x ≤ regionPeak (es ++ fs)) ∧
      runHeld 0 runs ≤ regionPeak (es ++ fs) := by
  have h := regionRun_le runs es fits
  have a := regionPeak_append es fs
  have held : (regionFold es).held ≤ regionPeak es := by
    unfold regionPeak
    exact Nat.le_max_right _ _
  exact ⟨fun x hx => Nat.le_trans (h.1 x hx) a.1, Nat.le_trans h.2 (Nat.le_trans held a.1)⟩

/-- T8: a complete or stopped region run is a child that fits (cumulative, r, regionPeak). -/
theorem regionRun_child (runs : List RegionRun) (es fs : List RegionEvent)
    (fits : FitsAll runs es) (c r e : Nat) (he : e ≤ r) :
    Fits (.child (runPoints 0 runs ++ [runHeld 0 runs]) e)
      (.child c r (regionPeak (es ++ fs))) := by
  have h := regionRun_prefix_le runs es fs fits
  simp only [Fits]
  refine ⟨fun x hx => ?_, he⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact h.1 x hx
  · rw [List.mem_singleton.mp hx]
    exact h.2

/-! Closed checks: consultant-47's two counterexamples, retained + a later child peak, and the
run points that attain each peak. -/

theorem peak_empty : regionPeak [] = 0 := by decide
theorem peak_leaf : regionPeak [.own 1] = 1 := by decide
theorem peak_after_child : regionPeak [.child 1 1 1, .own 100] = 101 := by decide
theorem peak_retained_then_child : regionPeak [.child 2 2 2, .child 9 0 3] = 5 := by decide
theorem points_leaf : runPoints 0 [.own 1] = [1] := by decide
theorem points_after_child : runPoints 0 [.child [1] 1, .own 100] = [1, 101] := by decide
theorem points_retained_then_child :
    runPoints 0 [.child [2] 2, .child [3] 0] = [2, 5] := by decide

end FvapiProof.Store.CostRegion
