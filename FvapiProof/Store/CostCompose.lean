import FvapiProof.Store.CostTyped
import FvapiRef.Store.CostCompose

/-! E-A40 slice 2b: every outcome sequence of a request-ticket prefix stays within the folded
prefix envelope (`runTwin_le`): each ticket's twin is bounded at its actual predecessor state, and
the growth transformer dominates every outcome, so the envelope computed from the basis covers
whatever the predecessors did. -/
namespace FvapiProof.Store.CostCompose

open Fvapi.Store Fvapi.Store.Cost

theorem requestBound_eq (s : State) (context : Context) (intent : Intent) (key : Option String)
    (facts : Facts) :
    requestBound s context intent key facts = requestBoundOf (summary s) context intent key facts :=
  rfl

theorem requestBoundOf_mono {σ τ : Summary} (h : σ ≤ τ) (context : Context) (intent : Intent)
    (key : Option String) (facts : Facts) :
    requestBoundOf σ context intent key facts ≤ requestBoundOf τ context intent key facts := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  unfold requestBoundOf
  omega

theorem requestGrowth_mono {σ τ : Summary} (h : σ ≤ τ) : requestGrowth σ ≤ requestGrowth τ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨Nat.add_le_add_right h₁ 1, h₂, Nat.add_le_add_right h₃ 1, Nat.add_le_add_right h₄ 4, h₅⟩

theorem le_requestGrowth (σ : Summary) : σ ≤ requestGrowth σ :=
  ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_succ _, Nat.le_add_right _ 4, Nat.le_refl _⟩

theorem prefixBound_mono {σ τ : Summary} (h : σ ≤ τ) (tickets : List RequestTicket) :
    prefixBound σ tickets ≤ prefixBound τ tickets := by
  induction tickets generalizing σ τ with
  | nil => exact Nat.le_refl _
  | cons ticket rest ih =>
    obtain ⟨context, intent, key, facts⟩ := ticket
    unfold prefixBound
    exact Nat.add_le_add (requestBoundOf_mono h context intent key facts)
      (ih (requestGrowth_mono h))

/-- One request's `proposeRequest` grows the summary within `requestGrowth` (replay: audit +
authority event; created: + origin, row, audit, event; the fresh row holds no attempts). -/

private theorem push_newest {α : Type} (h : Hist α) (xs : List α) :
    (h ++ xs).newest = xs.reverse ++ h.newest := by
  show (Hist.pushMany h xs).newest = _
  unfold Hist.pushMany
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty]
  · exact List.reverseAux_eq

private theorem push_size {α : Type} (h : Hist α) (xs : List α) :
    (h ++ xs).size = h.size + xs.length := by
  show (Hist.pushMany h xs).size = _
  unfold Hist.pushMany
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty]
  · rfl

private theorem pushMany_size {α : Type} (h : Hist α) (xs : List α) :
    (h.pushMany xs).size = h.size + xs.length := push_size h xs

theorem proposeRequest_summary {s next : State} {context : Context} {intent : Intent}
    {key : Option String} {facts : Facts} {ids : Selection} {result : Result}
    (h : proposeRequest s context intent key facts ids = .ok (next, result)) :
    summary next ≤ requestGrowth (summary s) := by
  unfold proposeRequest at h
  split at h
  · rename_i origin _
    cases hr : latestRow s context.actor.caller origin.id with
    | none => rw [hr] at h; cases h
    | some row =>
      rw [hr] at h
      cases h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [summary, requestGrowth, extend, stateSize, attemptCells, pushMany_size, push_newest,
          push_size, Hist.length] <;> omega
  · cases hi : ids.row with
    | none => rw [hi] at h; cases h
    | some id =>
      rw [hi] at h
      cases h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [summary, requestGrowth, extend, stateSize, attemptCells, firstRow, pushMany_size,
          push_newest, push_size, Hist.length, Hist.empty] <;> omega

theorem twin_summary (policy : OwnerPolicy) (s : State) (context : Context) (intent : Intent)
    (key : Option String) (facts : Facts) :
    summary (typedRequestTwin policy s context intent key facts).1.1 ≤
      requestGrowth (summary s) := by
  unfold typedRequestTwin
  dsimp only
  repeat' split
  all_goals first
    | exact le_requestGrowth _
    | exact proposeRequest_summary (by assumption)

theorem runTwin_le (policy : OwnerPolicy) (s : State) (tickets : List RequestTicket) :
    (runTwin policy s tickets).2 ≤ prefixBound (summary s) tickets := by
  induction tickets generalizing s with
  | nil => exact Nat.le_refl _
  | cons ticket rest ih =>
    obtain ⟨context, intent, key, facts⟩ := ticket
    simp only [runTwin, prefixBound]
    have head := FvapiProof.Store.CostTyped.typedRequestTwin_objects_le policy s context intent
      key facts
    rw [requestBound_eq] at head
    have tail := ih (typedRequestTwin policy s context intent key facts).1.1
    have grow := prefixBound_mono (twin_summary policy s context intent key facts) rest
    omega

end FvapiProof.Store.CostCompose
