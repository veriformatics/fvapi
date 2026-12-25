import FvapiProof.Store.SectionDelta
import FvapiProof.Store.A3Seal
import FvapiProof.Store.A1Points

open private Fvapi.Store.finishLive from Fvapi.Store.Seal
open private Fvapi.Store.Startup.reconstruct from Fvapi.Store.Startup

/-! Store walks SW-A2 + SW-A1: a root's point sidecars are exact for its state — the origin +
answer id sets hold exactly the ids of its origins and answers (their union = `allocatedHas`); the
entry map answers each identity with its oldest entry (`entryAt`); the receipt set holds exactly
its deliveries' printed receipts — for any histories (no validity premise): empty at genesis, built
from the reconstructed state on both startup routes (K9's startup owner), extended by the batch's
NEW suffixes through the shipped seal `sealBatchPoints` (`sealBatchA3` + the extended sidecars). -/
namespace FvapiProof.Store.A2Points

open Fvapi.Store FvapiProof.Store.SectionDelta

structure PointsExact (points : PointSidecars) (state : State) : Prop where
  originIds : ∀ id, points.originIds.contains id = state.origins.any (·.id == id)
  answerIds : ∀ id, points.answerIds.contains id = state.answers.any (·.id == id)
  entries : ∀ key : EntryKey,
    points.entries.get? key = state.entries.find? fun e => e.identity == ⟨key.1, key.2⟩
  receipts : ∀ v, points.receipts.contains (Fvapi.Json.print v) =
    state.deliveries.any fun pair => Decidable.decide (pair.2 = v)

theorem PointsExact.allocated {points : PointSidecars} {state : State}
    (exact : PointsExact points state) (id : String) :
    points.allocated id = allocatedHas state id := by
  simp only [PointSidecars.allocated, allocatedHas, exact.originIds id, exact.answerIds id]

theorem compare_beq (a b : String) : (compare a b == .eq) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact Std.LawfulEqCmp.compare_eq_iff_eq

theorem contains_foldl {β : Type} (f : β → String) : ∀ (xs : List β) (ids : IdSet)
    (id : String), (xs.foldl (fun ids x => ids.insert (f x)) ids).contains id =
      (ids.contains id || xs.any fun x => f x == id)
  | [], ids, id => by simp
  | x :: xs, ids, id => by
    rw [List.foldl_cons, contains_foldl f xs, Std.TreeSet.contains_insert, compare_beq,
      List.any_cons]
    cases f x == id <;> cases ids.contains id <;> simp

/-- A history set of `base` extended by the NEW suffix of a history extending `base`'s. -/
theorem contains_extend {β : Type} (f : β → String) {old new : Hist β} {ids : IdSet}
    (exact : ∀ id, ids.contains id = old.any (fun x => f x == id))
    (grown : old.toList <+: new.toList) (id : String) :
    ((new.drop old.length).foldl (fun ids x => ids.insert (f x)) ids).contains id =
      new.any (fun x => f x == id) := by
  obtain ⟨suffix, hs⟩ := grown
  rw [contains_foldl f, exact id]
  simp only [FvapiProof.Store.Hist.any_eq, FvapiProof.Store.Hist.drop_eq,
    FvapiProof.Store.Hist.length_eq, ← hs, List.drop_left, List.any_append]

/-- The sidecars of `base` extended by the NEW suffixes of a state whose origins, answers, entries
+ deliveries extend `base`'s are exact for that state. -/
theorem pointsExact_extend {points : PointSidecars} {base state : State}
    (exact : PointsExact points base) (origins : base.origins.toList <+: state.origins.toList)
    (answers : base.answers.toList <+: state.answers.toList)
    (entries : base.entries.toList <+: state.entries.toList)
    (deliveries : base.deliveries.toList <+: state.deliveries.toList) :
    PointsExact (points.extend (StateDelta.of base state)) state :=
  ⟨contains_extend Origin.id exact.originIds origins,
    contains_extend Answer.id exact.answerIds answers,
    A1Points.get?_extend_entries exact.entries entries,
    A1Points.contains_extend_receipts exact.receipts deliveries⟩

theorem contains_empty {β : Type} (f : β → String) {h : Hist β} (empty : h.toList = [])
    (id : String) : (({} : IdSet)).contains id = h.any (fun x => f x == id) := by
  rw [FvapiProof.Store.Hist.any_eq, empty, List.any_nil]
  exact Std.TreeSet.contains_emptyc

theorem pointsExact_empty {state : State} (origins : state.origins.toList = [])
    (answers : state.answers.toList = []) (entries : state.entries.toList = [])
    (deliveries : state.deliveries.toList = []) : PointsExact {} state :=
  ⟨contains_empty Origin.id origins, contains_empty Answer.id answers,
    A1Points.get?_empty_entries entries, A1Points.contains_empty_receipts deliveries⟩

theorem contains_full {β : Type} (f : β → String) (h : Hist β) (id : String) :
    ((h.drop 0).foldl (fun ids x => ids.insert (f x)) ({} : IdSet)).contains id =
      h.any (fun x => f x == id) := by
  rw [contains_foldl f, FvapiProof.Store.Hist.drop_eq, List.drop_zero,
    FvapiProof.Store.Hist.any_eq, Std.TreeSet.contains_emptyc, Bool.false_or]

theorem pointsExact_ofState (state : State) :
    PointsExact (PointSidecars.ofState state) state :=
  ⟨contains_full Origin.id state.origins, contains_full Answer.id state.answers,
    A1Points.get?_full_entries state.entries, A1Points.contains_full_receipts state.deliveries⟩

/-- SW-A1 `entryAt` from the entry map. -/
theorem PointsExact.entryAt {points : PointSidecars} {state : State}
    (exact : PointsExact points state) (e : EntryId) :
    points.entries.get? (e.id, e.revision) = Fvapi.Store.entryAt state e :=
  exact.entries (e.id, e.revision)

/-- SW-A1 C07 from the entry map: the receipt's exact tuple names a held identity. -/
theorem PointsExact.issueEntryRetained {points : PointSidecars} {state : State}
    (exact : PointsExact points state) (receipt : Fvapi.Json.Value) :
    (match entryKeyOf? (field receipt "entry") with
      | some key => points.entries.contains key
      | none => false) = Decidable.decide (IssueEntryRetained state receipt) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  unfold IssueEntryRetained
  cases hk : entryKeyOf? (field receipt "entry") with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro entry _ same
    have back := (A1Points.entryKeyOf?_eq_some
      (key := (entry.identity.id, entry.identity.revision))).mpr same
    rw [hk] at back
    cases back
  | some key =>
    have tuple := A1Points.entryKeyOf?_eq_some.mp hk
    dsimp only
    rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?,
      exact.entries key, FvapiProof.Store.Hist.find?_eq, List.find?_isSome]
    simp only [A1Points.identity_beq, decide_eq_true_eq, tuple, A1Points.tuple_eq,
      FvapiProof.Store.Hist.mem_toList]

/-- `finishLive`'s root carries empty point sidecars. -/
theorem finishLive_points {founder : String} {hash : Hash} {state : State}
    {data : CandidateData} {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)}
    {now : Nat} {root : SealedRoot}
    (ran : Fvapi.Store.finishLive founder hash state data layout before now = .ok root) :
    root.points = {} := by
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

/-- Genesis: no origins, no answers, empty sidecars. -/
theorem genesis_points {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder sha256 store now = .ok root) :
    PointsExact root.points root.state := by
  have empty : root.points = {} := by
    unfold sealGenesisLive at sealed
    exact finishLive_points sealed
  rw [empty, FvapiProof.Store.N6Seal.finishLive_state sealed]
  exact pointsExact_empty rfl rfl rfl rfl

/-- A reconstructed (opened) root's sidecars = `PointSidecars.ofState` of its state. -/
theorem reconstruct_points {hash : Hash} {limits : Limits}
    {current generation : Fvapi.Json.Value} {root : AnyRecordRef} {cache : ReadCache}
    {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache
      selected = .ok sealed) :
    sealed.points = PointSidecars.ofState sealed.state := by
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

/-- Both startup routes: the opened root's sidecars are exact for its state. -/
theorem startup_points {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    PointsExact sealed.points sealed.state := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  rw [reconstruct_points recon]
  exact pointsExact_ofState _

/-- The shipped seal = the A3 seal + the extended sidecars (G4's factory rewrite). -/
theorem sealBatchPoints_eq (founder : String) (limits : Limits) (before : SealedRoot)
    (state : State) (candidate : CandidateData) (now : Nat) :
    sealBatchPoints founder limits before state candidate now =
      (sealBatchA3 founder limits before state candidate now).map fun root =>
        { root with
          points := before.points.extend (StateDelta.of before.state state)
          basisIdx := (before.basisIdx.extend
            (state.authority.drop before.state.authority.length)).withHead state } :=
  rfl

/-- A successful shipped seal = a successful A3 seal with the extended sidecars. -/
theorem sealBatchPoints_ok {founder : String} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchPoints founder limits before state candidate now = .ok root) :
    ∃ a3, sealBatchA3 founder limits before state candidate now = .ok a3 ∧
      root = { a3 with
        points := before.points.extend (StateDelta.of before.state state)
        basisIdx := (before.basisIdx.extend
          (state.authority.drop before.state.authority.length)).withHead state } := by
  rw [sealBatchPoints_eq] at sealed
  obtain ⟨a3, ran, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sealed
  exact ⟨a3, ran, rfl⟩

end FvapiProof.Store.A2Points
