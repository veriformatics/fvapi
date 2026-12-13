import FvaRecheck.Policy

/-! C2 + C3: `Policy.eval` decides `Pass` and `covered` decides `Covered`, for every input; under
`Covered` an accepting canary run is caught by another kernel's reject. -/

namespace FvaRecheck

theorem Status.admissible_iff (d : Declines) (s : Status) :
    s.admissible d = true ↔ s.Admissible d := by
  cases s <;> cases d <;> simp [Status.admissible, Status.Admissible]

theorem complete_iff (sel : List String) (runs : List Run) :
    complete sel runs = true ↔ Complete sel runs := by
  simp [complete, Complete, and_assoc]

theorem acceptedOutside_iff (l : String) (runs : List Run) :
    acceptedOutside l runs = true ↔ ∃ r ∈ runs, r.lineage ≠ l ∧ r.status = .accept := by
  simp [acceptedOutside]

theorem Policy.eval_iff (p : Policy) (sel : List String) (runs : List Run) :
    p.eval sel runs = true ↔ Pass p sel runs := by
  unfold Policy.eval Pass
  cases h : p.independentOf <;>
    simp [complete_iff, Status.admissible_iff, acceptedOutside_iff, and_assoc]

theorem oncePerPair_iff (sel bad : List String) (runs : List CanaryRun) :
    oncePerPair sel bad runs = true ↔
      ∀ k ∈ sel, ∀ n ∈ bad,
        (runs.filter fun c => c.kernel = k ∧ c.canary = n).length = 1 := by
  simp [oncePerPair]

theorem acceptCaught_iff (known : List (String × String)) (runs : List CanaryRun)
    (c : CanaryRun) :
    acceptCaught known runs c = true ↔
      (c.status = .accept →
        (c.kernel, c.canary) ∈ known ∧ ∃ d ∈ runs, d.canary = c.canary ∧ d.status = .reject) := by
  by_cases h : c.status = .accept <;> simp [acceptCaught, h]

theorem covered_iff (sel bad : List String) (known : List (String × String))
    (runs : List CanaryRun) :
    covered sel bad known runs = true ↔ Covered sel bad known runs := by
  simp only [covered, Covered, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, oncePerPair_iff, List.all_eq_true, acceptCaught_iff, List.contains_iff_mem,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hs, hsn⟩, hb⟩, hbn⟩, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨hs, hsn, hb, hbn, h1, fun c hc => h2 c hc, h3, h4⟩
  · rintro ⟨hs, hsn, hb, hbn, h1, h2, h3, h4⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hs, hsn⟩, hb⟩, hbn⟩, h1⟩, fun c hc => h2 c hc⟩, h3⟩, h4⟩

/-- Under `Covered` a reject that catches an accept comes from another kernel: each (kernel,
canary) pair runs once, and one run cannot both accept and reject. -/
theorem Covered.reject_other {sel bad : List String} {known : List (String × String)}
    {runs : List CanaryRun} (h : Covered sel bad known runs) {c d : CanaryRun} (hc : c ∈ runs)
    (hd : d ∈ runs) (hacc : c.status = .accept) (hrej : d.status = .reject)
    (hcan : d.canary = c.canary) : d.kernel ≠ c.kernel := by
  intro hk
  obtain ⟨-, -, -, -, h1, h2, -, -⟩ := h
  have hlen := h1 c.kernel (h2 c hc).1 c.canary (h2 c hc).2
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
  have mc : c ∈ runs.filter fun x => x.kernel = c.kernel ∧ x.canary = c.canary := by
    simp [hc]
  have md : d ∈ runs.filter fun x => x.kernel = c.kernel ∧ x.canary = c.canary := by
    simp [hd, hk, hcan]
  rw [ha, List.mem_singleton] at mc md
  have : c = d := mc.trans md.symm
  rw [this, hrej] at hacc
  cases hacc

end FvaRecheck
