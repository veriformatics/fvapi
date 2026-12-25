import FvapiProof.Store.K2Sizes
import FvapiProof.Store.A3Positions

open private Fvapi.Store.finishLive from Fvapi.Store.Seal
open private Fvapi.Store.Startup.reconstruct from Fvapi.Store.Startup

/-! Store walks SW-A3 (A3b): the root's attempt-position sidecar is exact at genesis (empty, no
revisions), on both startup routes (`reconstruct` builds it from the reconstructed state: K9's
startup owner) and through the shipped seal `sealBatchA3` (= `sealBatchChunksSized` + the sidecar
extended by the batch's NEW revisions). -/
namespace FvapiProof.Store.A3Seal

open Fvapi.Store FvapiProof.Store.A3Positions

/-- `finishLive`'s root carries no position sidecar. -/
theorem finishLive_positions {founder : String} {hash : Hash} {state : State}
    {data : CandidateData} {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)}
    {now : Nat} {root : SealedRoot}
    (ran : Fvapi.Store.finishLive founder hash state data layout before now = .ok root) :
    root.positions = {} := by
  unfold Fvapi.Store.finishLive at ran
  dsimp only at ran
  by_cases same : founder = state.founder
  case neg =>
    simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at ran
  obtain ⟨⟨written, reference⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨_, _, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  rfl

theorem sealGenesisLive_positions {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder sha256 store now = .ok root) : root.positions = {} := by
  unfold sealGenesisLive at sealed
  exact finishLive_positions sealed

/-- Genesis: no revisions, an empty sidecar. -/
theorem genesis_positions {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder sha256 store now = .ok root) :
    PositionsExact root.positions root.state := by
  rw [sealGenesisLive_positions sealed, FvapiProof.Store.N6Seal.finishLive_state sealed]
  exact positionsExact_empty rfl

/-- A reconstructed (opened) root's sidecar = `PositionIndex.ofState` of its state. -/
theorem reconstruct_positions {hash : Hash} {limits : Limits}
    {current generation : Fvapi.Json.Value} {root : AnyRecordRef} {cache : ReadCache}
    {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache
      selected = .ok sealed) :
    sealed.positions = PositionIndex.ofState sealed.state := by
  open FvapiProof.Store.StartupSound in
  unfold Fvapi.Store.Startup.reconstruct at accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨values, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨initial, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨⟨working, data⟩, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨authority, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨requests, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨answers, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨changes, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨views, -, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  rfl

/-- Both startup routes: the opened root's sidecar is exact for its state. -/
theorem startup_positions {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    PositionsExact sealed.positions sealed.state := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  rw [reconstruct_positions recon]
  exact positionsExact_ofState _

/-- The shipped seal = the sized seal + the extended sidecar (G4's factory rewrite). -/
theorem sealBatchA3_eq (founder : String) (limits : Limits) (before : SealedRoot) (state : State)
    (candidate : CandidateData) (now : Nat) :
    sealBatchA3 founder limits before state candidate now =
      (sealBatchChunksSized founder limits before state candidate now).map fun root =>
        { root with
          positions := before.positions.extend
            (state.revisions.drop before.state.revisions.length) } :=
  rfl

/-- A successful shipped seal = a successful sized seal with the extended sidecar. -/
theorem sealBatchA3_ok {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchA3 founder limits before state candidate now = .ok root) :
    ∃ sized, sealBatchChunksSized founder limits before state candidate now = .ok sized ∧
      root = { sized with
        positions := before.positions.extend
          (state.revisions.drop before.state.revisions.length) } := by
  rw [sealBatchA3_eq] at sealed
  obtain ⟨sized, ran, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sealed
  exact ⟨sized, ran, rfl⟩

end FvapiProof.Store.A3Seal
