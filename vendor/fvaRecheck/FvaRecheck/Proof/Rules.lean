import FvaRecheck.Rules

/-! C4: `classify` gives the one status `Classify` specifies, for every regex parameter, rule list
and observation. -/

namespace FvaRecheck

theorem linesTR_go (b cur : List UInt8) (acc : List (List UInt8)) :
    linesTR.go b cur acc = acc.reverse ++ lines.go b cur := by
  induction b generalizing cur acc with
  | nil => simp [linesTR.go, lines.go]
  | cons c rest ih =>
    by_cases h : c = 10
    · simp [linesTR.go, lines.go, h, ih]
    · simp [linesTR.go, lines.go, h, ih]

theorem linesTR_eq (b : List UInt8) : linesTR b = lines b := by
  simp [linesTR, lines, linesTR_go]

/-- The indices `i ≤ l.length` with `m` a prefix of `l.drop i`, searched from the last. -/
def lastIdx {α : Type} [BEq α] (m l : List α) : Option Nat :=
  (List.range (l.length + 1)).reverse.find? fun i => m.isPrefixOf (l.drop i)

theorem lastIdx_cons {α : Type} [BEq α] (m : List α) (c : α) (t : List α) :
    lastIdx m (c :: t) =
      ((lastIdx m t).map (· + 1)).or (if m.isPrefixOf (c :: t) then some 0 else none) := by
  unfold lastIdx
  rw [List.length_cons, List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse,
    List.find?_append, List.find?_map]
  cases h : m.isPrefixOf (c :: t) <;>
    simp [Function.comp_def, List.drop_succ_cons, h]

theorem lastAt_eq {α : Type} [BEq α] (m l : List α) (k : Nat) (acc : Option Nat) :
    lastAt m l k acc = ((lastIdx m l).map (· + k)).or acc := by
  induction l generalizing k acc with
  | nil =>
    cases h : m.isPrefixOf ([] : List α) <;>
      simp [lastAt, lastIdx, h]
  | cons c t ih =>
    rw [lastAt, ih, lastIdx_cons]
    cases hl : lastIdx m t <;> cases h : m.isPrefixOf (c :: t) <;> simp <;> omega

theorem afterLastTR_eq (m l : List UInt8) : afterLastTR m l = afterLast m l := by
  simp [afterLastTR, afterLast, lastAt_eq, lastIdx]

theorem Select.run_eq (sel : Select) (b : List UInt8) : sel.run b = sel.apply b := by
  cases sel <;> simp [Select.run, Select.apply, linesTR_eq, afterLastTR_eq]

theorem beforeLastTR_eq (m s : String) : beforeLastTR m s = beforeLast m s := by
  simp only [beforeLastTR, beforeLast, lastAt_eq, lastIdx, Option.or_none]
  cases (List.range (s.toList.length + 1)).reverse.find?
      (fun i => m.toList.isPrefixOf (s.toList.drop i)) <;> simp

theorem Detail.render_eq (re : Search) (o : Obs) (d : Detail) :
    d.render re o = d.text re o := by
  obtain ⟨source, cutLast, cap⟩ := d
  cases source <;> simp [Detail.render, Detail.text, Select.run_eq, beforeLastTR_eq]

theorem Rule.result_eq (re : Search) (o : Obs) (r : Rule) : r.result re o = r.status re o := by
  unfold Rule.result Rule.status
  cases r.yields <;> simp [Detail.render_eq]

theorem isDigitsBetween_iff (pre suf r : List UInt8) :
    isDigitsBetween pre suf r = true ↔
      ∃ ds, r = pre ++ ds ++ suf ∧ ds ≠ [] ∧ ∀ c ∈ ds, 48 ≤ c ∧ c ≤ 57 := by
  simp only [isDigitsBetween, Bool.and_eq_true, List.isPrefixOf_iff_prefix,
    List.isSuffixOf_iff_suffix, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hs, hne, hd⟩
    refine ⟨_, ?_, hne, hd⟩
    have e1 := List.prefix_iff_eq_append.1 hp
    have e2 := List.suffix_iff_eq_append.1 hs
    rw [List.append_assoc, e2, e1]
  · rintro ⟨ds, rfl, hne, hd⟩
    have hmid : (pre ++ ds ++ suf).drop pre.length = ds ++ suf := by
      rw [List.append_assoc, List.drop_left]
    have htake : (ds ++ suf).take ((ds ++ suf).length - suf.length) = ds := by
      rw [List.length_append, Nat.add_sub_cancel, List.take_left]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc]; exact List.prefix_append _ _
    · rw [hmid]; exact List.suffix_append _ _
    · rw [hmid, htake]; exact hne
    · rw [hmid, htake]; exact hd

theorem Test.holds_iff (re : Search) (o : Obs) (t : Test) : t.holds re o = true ↔ t.Holds re o := by
  cases t with
  | eq s sel lit => simp [Test.holds, Test.Holds, Select.run_eq]
  | prefixAny s sel lits =>
    simp only [Test.holds, Test.Holds, Select.run_eq]
    cases sel.apply (o.stream s).bytes <;> simp
  | digitsBetween s sel pre suf =>
    simp only [Test.holds, Test.Holds, Select.run_eq]
    cases sel.apply (o.stream s).bytes <;> simp [isDigitsBetween_iff]
  | complete s => simp [Test.holds, Test.Holds]
  | regex s pat => simp [Test.holds, Test.Holds, Option.isSome_iff_ne_none]

theorem Rule.matches_iff (re : Search) (o : Obs) (n : Nat) (r : Rule) :
    r.matches re o n = true ↔ r.Matches re o n := by
  simp [Rule.matches, Rule.Matches, Test.holds_iff]

/-- `classify` satisfies `Classify`. -/
theorem classify_spec (re : Search) (rules : List Rule) (o : Obs) :
    Classify re rules o (classify re rules o) := by
  obtain ⟨e, out, err⟩ := o
  cases e with
  | setup m => simp [Classify, classify]
  | protocol m => simp [Classify, classify]
  | timedOut => simp [Classify, classify]
  | exited n =>
    simp only [Classify, classify]
    by_cases hn : 128 < n
    · exact Or.inl ⟨hn, by simp [hn]⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [ite_eq_right hn]
      simp only [Rule.result_eq]
      cases hf : rules.find? (·.matches re ⟨.exited n, out, err⟩ n) with
      | none =>
        refine Or.inr ⟨fun r hr hm => ?_, rfl⟩
        exact (List.find?_eq_none.1 hf r hr) ((Rule.matches_iff re _ n r).2 hm)
      | some r =>
        obtain ⟨hr, pre, post, hsplit, hpre⟩ := List.find?_eq_some_iff_append.1 hf
        refine Or.inl ⟨pre, r, post, hsplit, fun q hq hm => ?_, (Rule.matches_iff re _ n r).1 hr,
          rfl⟩
        have := hpre q hq
        rw [(Rule.matches_iff re _ n q).2 hm] at this
        exact absurd this (by decide)

/-- Whatever `Classify` admits is `classify`'s result. -/
theorem classify_unique {re : Search} {rules : List Rule} {o : Obs} {s : Option Status}
    (h : Classify re rules o s) : s = classify re rules o := by
  obtain ⟨e, out, err⟩ := o
  cases e with
  | setup m => simpa [Classify, classify] using h
  | protocol m => simpa [Classify, classify] using h
  | timedOut => simpa [Classify, classify] using h
  | exited n =>
    simp only [Classify] at h
    simp only [classify]
    rcases h with ⟨hn, rfl⟩ | ⟨hn, ⟨pre, r, post, hsplit, hpre, hr, rfl⟩ | ⟨hno, rfl⟩⟩
    · simp [hn]
    · have hf : rules.find? (·.matches re ⟨.exited n, out, err⟩ n) = some r := by
        refine List.find?_eq_some_iff_append.2 ⟨(Rule.matches_iff re _ n r).2 hr, pre, post,
          hsplit, fun q hq => ?_⟩
        have h1 := hpre q hq
        rw [← Rule.matches_iff re _ n q] at h1
        simpa using h1
      simp [show ¬ 128 < n by omega, hf, Rule.result_eq]
    · have hf : rules.find? (·.matches re ⟨.exited n, out, err⟩ n) = none :=
        List.find?_eq_none.2 fun q hq hm => hno q hq ((Rule.matches_iff re _ n q).1 hm)
      simp [show ¬ 128 < n by omega, hf, Rule.result_eq]

/-- `Classify` holds of exactly one value. -/
theorem Classify.unique {re : Search} {rules : List Rule} {o : Obs} {s s' : Option Status}
    (h : Classify re rules o s) (h' : Classify re rules o s') : s = s' :=
  (classify_unique h).trans (classify_unique h').symm

end FvaRecheck
