import FvapiProof.Store.N6Loop
import FvapiProof.Store.LiveSeal
import FvapiProof.Store.LiveStartup

open private Fvapi.Store.finishLive Fvapi.Store.appendItems Fvapi.Store.refreshViews
  from Fvapi.Store.Seal
open private Fvapi.Store.preparedLoop Fvapi.Store.preparedDemandLoop Fvapi.Store.finalizeOutcomes
  from Fvapi.Store.Apply

/-! Store walks SW-N6a: the sidecars stay exact through a batch. A batch's final state extends its
base (pure + demand loops, finalize included); the indexed seal extends the base's exact sidecars
by exactly the NEW entries ⇒ the sealed root's sidecars are exact for its state. With the genesis
(`genExact_empty`) and startup (`genExact_ofState`) cases this is the invariant the driver bridge
(review row SW-K1 G4) carries. -/
namespace FvapiProof.Store.N6Seal

open Fvapi.Store FvapiProof.Store.N6Index FvapiProof.Store.N6Chain FvapiProof.Store.N6Loop
  FvapiProof.Store.TierB

theorem finishLive_state {founder : String} {hash : Hash} {state : State}
    {data : CandidateData} {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)}
    {now : Nat} {root : SealedRoot}
    (finished : Fvapi.Store.finishLive founder hash state data layout before now = .ok root) :
    root.state = state := by
  unfold Fvapi.Store.finishLive at finished
  by_cases same : founder = state.founder
  case neg =>
    simp only [ne_eq, same, not_false_eq_true, ↓reduceIte] at finished
    cases finished
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at finished
  obtain ⟨⟨written, reference⟩, -, finished⟩ := bind_eq_ok finished
  try dsimp only at finished
  obtain ⟨_, -, finished⟩ := bind_eq_ok finished
  simp only [pure, Except.pure, Except.ok.injEq] at finished
  subst finished
  rfl

theorem sealBatchLive_state {founder : String} {hash : Hash} {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {root : SealedRoot}
    (sealed : sealBatchLive founder hash limits before state candidate now = .ok root) :
    root.state = state := by
  unfold sealBatchLive at sealed
  obtain ⟨⟨first, authority⟩, -, sealed⟩ := bind_eq_ok sealed
  obtain ⟨⟨second, requests⟩, -, sealed⟩ := bind_eq_ok sealed
  obtain ⟨⟨third, answers⟩, -, sealed⟩ := bind_eq_ok sealed
  obtain ⟨⟨fourth, changes⟩, -, sealed⟩ := bind_eq_ok sealed
  obtain ⟨⟨fifth, views⟩, -, sealed⟩ := bind_eq_ok sealed
  exact finishLive_state sealed

/-- Seal adoption: the indexed seal of a state extending the base keeps the sidecars exact. -/
theorem sealBatchIdx_exact {founder : String} {hash : Hash} {limits : Limits}
    {before : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    {after : SealedRoot}
    (sealed : sealBatchIdx founder hash limits before state candidate now = .ok after)
    (genExact : GenExact before.gens before.state) (rowExact : RowExact before.rows before.state)
    (grown : Extends before.state state) :
    GenExact after.gens after.state ∧ RowExact after.rows after.state := by
  unfold sealBatchIdx at sealed
  obtain ⟨root, liveSealed, rfl⟩ := map_eq_ok sealed
  have stateEq := sealBatchLive_state liveSealed
  dsimp only
  rw [stateEq]
  exact ⟨genExact_extend genExact grown.1, rowExact_extend rowExact grown.2⟩

/-- Genesis: a fresh root's sidecars are exact (its state holds no history). -/
theorem sealGenesisLive_exact {founder : String} {hash : Hash} {store : String} {now : Nat}
    {root : SealedRoot} (sealed : sealGenesisLive founder hash store now = .ok root) :
    GenExact root.gens root.state ∧ RowExact root.rows root.state := by
  have stateEq := finishLive_state sealed
  have gens : root.gens = {} := by
    unfold sealGenesisLive at sealed
    unfold Fvapi.Store.finishLive at sealed
    by_cases same : founder = founder
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte] at sealed
      obtain ⟨⟨written, reference⟩, -, sealed⟩ := bind_eq_ok sealed
      try dsimp only at sealed
      obtain ⟨_, -, sealed⟩ := bind_eq_ok sealed
      simp only [pure, Except.pure, Except.ok.injEq] at sealed
      subst sealed
      rfl
    · exact absurd rfl same
  have rows : root.rows = {} := by
    unfold sealGenesisLive at sealed
    unfold Fvapi.Store.finishLive at sealed
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at sealed
    obtain ⟨⟨written, reference⟩, -, sealed⟩ := bind_eq_ok sealed
    try dsimp only at sealed
    obtain ⟨_, -, sealed⟩ := bind_eq_ok sealed
    simp only [pure, Except.pure, Except.ok.injEq] at sealed
    subst sealed
    rfl
  rw [gens, rows, stateEq]
  exact ⟨genExact_empty rfl, rowExact_empty rfl⟩

/-! ### A batch's final state extends its base -/

theorem finalize_extends {α : Type} (base state : State) (outcomes : List (Except DecisionError α))
    (grown : Extends base state) :
    Extends base (Fvapi.Store.finalizeOutcomes base state outcomes).1 := by
  unfold Fvapi.Store.finalizeOutcomes
  split
  · exact extends_refl base
  · split
    · exact grown
    · exact extends_refl base

theorem preparedLoop_extends {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash) (before : State)
    (now : Nat) (start : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (batch : PreparedBatch), Extends before state →
      Fvapi.Store.preparedLoop policy hash before now start parse build inputs state data
        remaining outcomes reads = .ok batch → Extends before batch.state
  | [], state, data, remaining, outcomes, reads, batch, grown, ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    revert ran
    have final := finalize_extends before state outcomes.reverse grown
    generalize Fvapi.Store.finalizeOutcomes before state outcomes.reverse = finalized at final
    obtain ⟨final', finalized'⟩ := finalized
    intro ran
    simp only [Except.ok.injEq] at ran
    subst ran
    exact final
  | input :: rest, state, data, remaining, outcomes, reads, batch, grown, ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    split at ran
    · cases ran
    · exact preparedLoop_extends policy hash before now start parse build rest state data
        remaining _ _ batch grown ran
    · rename_i command _
      rw [decidePrepared_eq_fast] at ran
      refine preparedLoop_extends policy hash before now start parse build rest _ _ _ _ _ batch
        ?_ ran
      split
      · rename_i effect accepted
        exact extends_trans grown (decidePreparedFast_extends _ _ _ _ _ _ _ effect accepted)
      · exact grown

/-- The pure batch's prepared state extends the base (the seal's `Extends` premise). -/
theorem decideBatchPrepared_extends {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash)
    (before : State) (now : Nat) (entropy : List Entropy) (start : CandidateData)
    (inputs : List ρ) (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    {batch : PreparedBatch}
    (ran : decideBatchPrepared policy hash before now entropy start inputs parse build =
      .ok batch) :
    Extends before batch.state :=
  preparedLoop_extends policy hash before now start parse build inputs before start entropy [] []
    batch (extends_refl before) ran

theorem preparedDemandLoop_extends {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash)
    (before : State) (facts : Facts) (start : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (consumed : List Entropy), Extends before state →
      AllLeaves (fun result => ∀ batch, result = .ok batch → Extends before batch.state)
        (Fvapi.Store.preparedDemandLoop policy hash before facts start parse build inputs state
          data outcomes reads consumed)
  | [], state, data, outcomes, reads, consumed, grown => by
    simp only [Fvapi.Store.preparedDemandLoop]
    apply allLeaves_done
    intro batch ran
    simp only [Except.ok.injEq] at ran
    subst ran
    exact finalize_extends before state outcomes.reverse grown
  | input :: rest, state, data, outcomes, reads, consumed, grown => by
    simp only [Fvapi.Store.preparedDemandLoop]
    split
    · apply allLeaves_done
      intro batch ran
      cases ran
    · exact preparedDemandLoop_extends policy hash before facts start parse build rest state data
        _ _ consumed grown
    · apply allLeaves_bind
      intro first leaf
      obtain ⟨decision, nextData⟩ := first
      apply preparedDemandLoop_extends policy hash before facts start parse build rest
      split
      · rename_i effect accepted
        exact extends_trans grown (decidePreparedDemand_extends policy hash state _ facts data
          (build state) (decision, nextData) (leaf_serving _ _ leaf) effect accepted)
      · exact grown

/-- Startup (both routes: the model's resumed visit reaches `startup`'s result,
`startupBegin_sound`): the opened root's sidecars are exact for its state. -/
theorem startup_sidecars {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    GenExact sealed.gens sealed.state ∧ RowExact sealed.rows sealed.state := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  obtain ⟨-, -, -, -, gensEq, rowsEq⟩ := FvapiProof.Store.LiveStartup.reconstruct_live recon
  rw [gensEq, rowsEq]
  exact ⟨genExact_ofState _, rowExact_ofState _⟩

end FvapiProof.Store.N6Seal
