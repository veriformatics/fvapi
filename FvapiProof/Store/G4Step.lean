import FvapiProof.Store.K2CleanStartup
import FvapiProof.Store.StartupBind
import FvapiProof.Store.SurfaceBatchExact
import FvapiProof.Store.Model.PreservesComplete
import FvapiProof.Store.N6Chain
import FvapiProof.Store.ModelDemand
import FvapiProof.Store.F2Authority
import FvapiProof.Store.F2Startup
import FvapiProof.Store.K2Covered
import FvapiProof.Store.K2Sizes
import FvapiProof.Store.K7Step
import FvapiProof.Store.A3Seal
import FvapiProof.Store.A2Points
import FvapiProof.Store.A7Facts
import FvapiProof.Store.A5Basis
import FvapiProof.Store.FrozenRun

open private Fvapi.Store.attemptHeadIdx Fvapi.Store.attemptHead from Fvapi.Store.Prepare
open private Fvapi.Store.preparedLoopWith Fvapi.Store.propose Fvapi.Store.typedProposal
  Fvapi.Store.checkedWith Fvapi.Store.preparedLoop Fvapi.Store.finalizeOutcomes
  from Fvapi.Store.Apply
open private Fvapi.Store.writeDirectory from Fvapi.Store.Prepare
open private Fvapi.Store.Startup.view Fvapi.Store.Startup.graph Fvapi.Store.Startup.reconstruct
  from Fvapi.Store.Startup
open private Fvapi.Store.CandidateData.logical Fvapi.Store.logicalAddress
  Fvapi.Store.logicalCompare Fvapi.Store.insertObject Fvapi.Store.CandidateData.objects
  Fvapi.Store.objectCompare Fvapi.Store.objectAddress from Fvapi.Store.Candidates

/-! Store walks G4 (driver transport), layer 1: one batch step supplies the seal's premises.
This part: the candidate a batch builds keeps the bytes and the bindings of the data it starts
from (`DataGrows`): record + blob puts and directory writes change objects alone, `bind` adds a
binding only on an absent name (a conflicting rebind fails). -/
namespace FvapiProof.Store.G4Step

open Fvapi.Store Std FvapiProof.Store.LiveSeal FvapiProof.Store.K2Clean FvapiProof.Store.K2Index
  FvapiProof.Store.K2Seal FvapiProof.Store.F2Authority

section Grows

private instance : Ord (String × Nat) := lexOrd
private instance : Ord (String × String × Nat) := lexOrd
private instance : Ord (Nat × String × String × Nat) := lexOrd

private instance : Std.TransCmp Fvapi.Store.logicalCompare := by
  have same : Fvapi.Store.logicalCompare =
      (compare : Nat × String × String × Nat → Nat × String × String × Nat → Ordering) :=
    funext fun first => funext fun second =>
      FvapiProof.Store.StartupBind.logical_compare_lex first second
  rw [same]
  infer_instance

private instance : Std.LawfulEqCmp Fvapi.Store.logicalCompare := by
  have same : Fvapi.Store.logicalCompare =
      (compare : Nat × String × String × Nat → Nat × String × String × Nat → Ordering) :=
    funext fun first => funext fun second =>
      FvapiProof.Store.StartupBind.logical_compare_lex first second
  rw [same]
  infer_instance

private theorem logical_insert_get
    (map : Std.TreeMap (Nat × String × String × Nat) (LogicalRef × AnyRecordRef)
      Fvapi.Store.logicalCompare)
    (inserted selected : Nat × String × String × Nat) (value : LogicalRef × AnyRecordRef) :
    (map.insert inserted value).get? selected =
      if Fvapi.Store.logicalCompare inserted selected = .eq then some value
      else map.get? selected :=
  Std.TreeMap.getElem?_insert

/-- Bytes kept and every binding kept. -/
abbrev DataGrows (a b : CandidateData) : Prop := Keeps a b ∧ LogicalKeeps a b

theorem dataGrows_refl (a : CandidateData) : DataGrows a a :=
  ⟨keeps_refl a, fun _ _ found => found⟩

theorem dataGrows_trans {a b c : CandidateData} (first : DataGrows a b) (second : DataGrows b c) :
    DataGrows a c :=
  ⟨keeps_trans first.1 second.1, logicalKeeps_trans first.2 second.2⟩

theorem dataGrows_of_grown {a b : CandidateData} (grown : Grown a b) : DataGrows a b :=
  ⟨grown.1, logicalKeeps_of_same grown.2⟩

theorem putRecord_grows {data after : CandidateData} {hash : Hash} {kind : Kind}
    {payload : Fvapi.Json.Value} {reference : AnyRecordRef}
    (stored : data.putRecord hash kind payload = .ok (after, reference)) : DataGrows data after :=
  dataGrows_of_grown (grownRel.put stored)

theorem bind_grows {data after : CandidateData} {logical : LogicalRef} {reference : AnyRecordRef}
    (bound : data.bind logical reference = .ok after) : DataGrows data after := by
  have physical := FvapiProof.Store.StartupBind.bind_physical bound
  refine ⟨fun key bytes held => by rw [physical.1]; exact held, ?_⟩
  intro l r found
  unfold CandidateData.bind at bound
  dsimp only at bound
  split at bound
  · split at bound
    · cases bound
      exact found
    · cases bound
  · rename_i missing
    cases bound
    simp only
    rw [logical_insert_get]
    split
    · rename_i same
      have keySame := Std.LawfulEqCmp.eq_of_compare same
      rw [← keySame] at found
      rw [found] at missing
      cases missing
    · exact found

theorem putBlob_grows {data after : CandidateData} {hash : Hash} {bytes : Bytes}
    {reference : BlobRef} (stored : data.putBlob hash bytes = .ok (after, reference)) :
    DataGrows data after := by
  unfold CandidateData.putBlob at stored
  dsimp only at stored
  split at stored
  · cases stored
  · cases ins : Fvapi.Store.insertObject data (.blob ⟨hash bytes, bytes.length⟩) bytes with
    | error e =>
      simp [ins, bind, Except.bind] at stored
    | ok d =>
      simp only [ins, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at stored
      obtain ⟨rfl, -⟩ := stored
      exact ⟨FvapiProof.Store.LiveSeal.insertObject_keeps ins,
        logicalKeeps_of_same (insertObject_logical ins)⟩

private instance : Ord (Bool × String) := lexOrd

private instance : Std.TransCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second =>
      FvapiProof.Store.Startup.object_compare_pair first second
  rw [same]
  infer_instance

private instance : Std.LawfulEqCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second =>
      FvapiProof.Store.Startup.object_compare_pair first second
  rw [same]
  infer_instance

/-- The source merge's fold: present objects stay (an equal source is skipped, a different one
fails), absent ones are added. -/
private theorem merge_fold_keeps
    (base : Std.TreeMap (Bool × String) Bytes Fvapi.Store.objectCompare) :
    ∀ (entries : List ((Bool × String) × Bytes))
      (start out : Std.TreeMap (Bool × String) Bytes Fvapi.Store.objectCompare),
      (∀ a b, base.get? a = some b → start.get? a = some b) →
      entries.foldlM (fun objects pair =>
        match objects.get? pair.1 with
        | some existing => if existing = pair.2 then .ok objects else .error (.corrupt .graph)
        | none => .ok (objects.insert pair.1 pair.2)) start = (.ok out : Except ReadError _) →
      ∀ a b, base.get? a = some b → out.get? a = some b
  | [], start, out, held, ran => by
    simp only [List.foldlM_nil] at ran
    cases ran
    exact held
  | pair :: rest, start, out, held, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨next, step, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    refine merge_fold_keeps base rest next out ?_ ran
    intro a b found
    have before := held a b found
    split at step
    · split at step
      · cases step
        exact before
      · cases step
    · rename_i missing
      cases step
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
      split
      · rename_i same
        have keySame := Std.LawfulEqCmp.eq_of_compare same
        rw [← keySame] at before
        rw [before] at missing
        cases missing
      · rw [← Std.TreeMap.get?_eq_getElem?]
        exact before

/-- Reacquisition (`mergeSources`): the selected root's bindings, its bytes kept. -/
theorem mergeSources_grows {selected sources merged : CandidateData}
    (ran : selected.mergeSources sources = .ok merged) : DataGrows selected merged := by
  unfold CandidateData.mergeSources at ran
  obtain ⟨objects, folded, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  refine ⟨fun key bytes held => ?_, fun l r found => found⟩
  rw [Std.TreeMap.foldlM_eq_foldlM_toList] at folded
  have keeps := merge_fold_keeps (Fvapi.Store.CandidateData.objects selected) _ _ objects
    (fun _ _ found => found) folded
  unfold CandidateData.observe at held ⊢
  cases found : (Fvapi.Store.CandidateData.objects selected).get?
      (Fvapi.Store.objectAddress key) with
  | none =>
    rw [found] at held
    cases held
  | some b =>
    rw [found] at held
    simp only [Option.map_some, Option.getD_some] at held
    show ((objects.get? (Fvapi.Store.objectAddress key)).map SourceRead.bytes).getD .missing =
      .bytes bytes
    rw [keeps _ _ found]
    exact held

/-- A loop whose every step grows its data grows it end to end. -/
theorem forIn_grows {α : Type} {xs : List α}
    {f : α → CandidateData → Except ReadError (ForInStep CandidateData)}
    {start init out : CandidateData}
    (step : ∀ a d out, f a d = .ok out → ∃ d', out = .yield d' ∧ DataGrows d d')
    (inv : DataGrows start init) (ran : forIn xs init f = .ok out) : DataGrows start out := by
  refine FvapiProof.Store.N4Spine.forIn_preserves (fun d => DataGrows start d) f ?_ xs init out
    inv ran
  intro a d stepped holds ran₀
  obtain ⟨d', rfl, grows⟩ := step a d stepped ran₀
  exact ⟨d', rfl, dataGrows_trans holds grows⟩

set_option hygiene false in
/-- The attempt loop's step: two record puts and one directory write. -/
local macro "attempt_step" : tactic => `(tactic| (
  rintro attempt ⟨d₀, h₀⟩ step grows₀ stepped
  obtain ⟨⟨withFact, fact⟩, put1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
  obtain ⟨⟨withSegment, segment⟩, put2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
  split at stepped
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at stepped
  · split at stepped
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at stepped
    · obtain ⟨withDirectory, written, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
      simp only [pure, Except.pure, Except.ok.injEq] at stepped
      subst stepped
      exact ⟨_, rfl, dataGrows_trans grows₀ (dataGrows_trans (putRecord_grows put1)
        (dataGrows_trans (putRecord_grows put2)
          (dataGrows_of_grown (writeDirectory_rel grownRel _ _ 6 _ _ _ written))))⟩))

set_option hygiene false in
/-- The generation lookup, then the attempt loop + its return. -/
local macro "attempt_finish" : tactic => `(tactic| (
  cases hGen : introducedGenerationIdx gens base next (.row row.caller row.id row.revision) with
  | none => simp [hGen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | some generation =>
    simp only [hGen, pure_bind] at ran
    obtain ⟨⟨final, head⟩, loop, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact FvapiProof.Store.N4Spine.forIn_preserves
      (fun (s : CandidateData × Head) => DataGrows data s.1) _ (by attempt_step) _ _ _
      (dataGrows_refl data) loop))

theorem attemptHeadIdx_grows {gens : GenIndex} {rows : RowIndex} {base : State}
    {founder : String} {hash : Hash} {before next : State} {data : CandidateData} {row : Row}
    {out : CandidateData × Fvapi.Json.Value}
    (ran : Fvapi.Store.attemptHeadIdx gens rows base founder hash before next data row =
      .ok out) : DataGrows data out.1 := by
  unfold Fvapi.Store.attemptHeadIdx at ran
  dsimp only at ran
  cases hOld : latestRowIdx rows base before row.caller row.id with
  | none =>
    simp only [hOld, pure_bind] at ran
    attempt_finish
  | some old =>
    simp only [hOld] at ran
    split at ran
    · simp only [pure_bind] at ran
      attempt_finish
    · split at ran
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
      · simp only [pure_bind] at ran
        split at ran
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
        · first
            | simp only [pure_bind] at ran
            | simp only [pure, Except.pure] at ran
          attempt_finish

/-- The batch's record builder keeps the bytes + bindings of the data it starts from. -/
theorem prepareRecordsIdx_grows {gens : GenIndex} {rows : RowIndex} {base : State}
    {founder : String} {hash : Hash} {before : State} {start : CandidateData} {next : State}
    {result : Result} {data : CandidateData}
    (ran : prepareRecordsIdx gens rows base founder hash before start next result = .ok data) :
    DataGrows start data := by
  unfold prepareRecordsIdx at ran
  dsimp only at ran
  obtain ⟨d1, l1, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d2, l2, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d3, l3, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d4, l4, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d5, l5, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d6, l6, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d7, l7, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d8, l8, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  have g1 : DataGrows start d1 := forIn_grows (fun audit d out stepped => by
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨⟨w2, c2⟩, p2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w3, b3, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1)
      (dataGrows_trans (putRecord_grows p2) (bind_grows b3))⟩) (dataGrows_refl start) l1
  have g2 : DataGrows start d2 := forIn_grows (fun origin d out stepped => by
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g1 l2
  have g3 : DataGrows start d3 := forIn_grows (fun row d out stepped => by
    obtain ⟨⟨w1, a1⟩, h1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨⟨w2, c2⟩, p2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w3, b3, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (attemptHeadIdx_grows h1)
      (dataGrows_trans (putRecord_grows p2) (bind_grows b3))⟩) g2 l3
  have g4 : DataGrows start d4 := forIn_grows (fun answer d out stepped => by
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g3 l4
  have g5 : DataGrows start d5 := forIn_grows (fun pair d out stepped => by
    obtain ⟨entry, payload⟩ := pair
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g4 l5
  have g6 : DataGrows start d6 := forIn_grows (fun entry d out stepped => by
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g5 l6
  have g7 : DataGrows start d7 := forIn_grows (fun pair d out stepped => by
    obtain ⟨operation, payload⟩ := pair
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g6 l7
  exact forIn_grows (fun reference d out stepped => by
    obtain ⟨w1, b1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, bind_grows b1⟩) g7 l8

set_option hygiene false in
/-- The generation lookup, then the attempt loop + its return. -/
local macro "attempt_finish_frozen" : tactic => `(tactic| (
  cases hGen : introducedGeneration next (.row row.caller row.id row.revision) with
  | none => simp [hGen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | some generation =>
    simp only [hGen, pure_bind] at ran
    obtain ⟨⟨final, head⟩, loop, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact FvapiProof.Store.N4Spine.forIn_preserves
      (fun (s : CandidateData × Head) => DataGrows data s.1) _ (by attempt_step) _ _ _
      (dataGrows_refl data) loop))

theorem attemptHead_grows {readHead : HeadReader}
    {founder : String} {hash : Hash} {before next : State} {data : CandidateData} {row : Row}
    {out : CandidateData × Fvapi.Json.Value}
    (ran : Fvapi.Store.attemptHead readHead founder hash before next data row = .ok out) :
    DataGrows data out.1 := by
  unfold Fvapi.Store.attemptHead at ran
  dsimp only at ran
  cases hOld : latestRow before row.caller row.id with
  | none =>
    simp only [hOld, pure_bind] at ran
    attempt_finish_frozen
  | some old =>
    simp only [hOld] at ran
    split at ran
    · simp only [pure_bind] at ran
      attempt_finish_frozen
    · split at ran
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
      · simp only [pure_bind] at ran
        split at ran
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
        · first
            | simp only [pure_bind] at ran
            | simp only [pure, Except.pure] at ran
          attempt_finish_frozen

/-- The frozen record builder (`prepareRecords`): the same growth. -/
theorem prepareRecords_grows {readHead : HeadReader}
    {founder : String} {hash : Hash} {before : State} {start : CandidateData} {next : State}
    {result : Result} {data : CandidateData}
    (ran : prepareRecords readHead founder hash before start next result = .ok data) :
    DataGrows start data := by
  unfold prepareRecords at ran
  dsimp only at ran
  obtain ⟨d1, l1, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d2, l2, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d3, l3, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d4, l4, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d5, l5, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d6, l6, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d7, l7, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨d8, l8, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  have g1 : DataGrows start d1 := forIn_grows (fun audit d out stepped => by
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨⟨w2, c2⟩, p2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w3, b3, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1)
      (dataGrows_trans (putRecord_grows p2) (bind_grows b3))⟩) (dataGrows_refl start) l1
  have g2 : DataGrows start d2 := forIn_grows (fun origin d out stepped => by
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g1 l2
  have g3 : DataGrows start d3 := forIn_grows (fun row d out stepped => by
    obtain ⟨⟨w1, a1⟩, h1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨⟨w2, c2⟩, p2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w3, b3, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (attemptHead_grows h1)
      (dataGrows_trans (putRecord_grows p2) (bind_grows b3))⟩) g2 l3
  have g4 : DataGrows start d4 := forIn_grows (fun answer d out stepped => by
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g3 l4
  have g5 : DataGrows start d5 := forIn_grows (fun pair d out stepped => by
    obtain ⟨entry, payload⟩ := pair
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g4 l5
  have g6 : DataGrows start d6 := forIn_grows (fun entry d out stepped => by
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g5 l6
  have g7 : DataGrows start d7 := forIn_grows (fun pair d out stepped => by
    obtain ⟨operation, payload⟩ := pair
    obtain ⟨⟨w1, c1⟩, p1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    obtain ⟨w2, b2, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, dataGrows_trans (putRecord_grows p1) (bind_grows b2)⟩) g6 l7
  exact forIn_grows (fun reference d out stepped => by
    obtain ⟨w1, b1, stepped⟩ := FvapiProof.Store.TierB.bind_eq_ok stepped
    simp only [pure, Except.pure, Except.ok.injEq] at stepped
    subst stepped
    exact ⟨_, rfl, bind_grows b1⟩) g7 l8

/-- One prepared decision keeps or grows the data it starts from (its build's result on an
accepted command, else the same data). -/
theorem decidePreparedFastWith_grows {checker : ConstructionChecker} {policy : OwnerPolicy}
    {hash : Hash} {before : State} {command : Command} {facts : Facts} {base : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData}
    (buildGrows : ∀ d next res d', build d next res = .ok d' → DataGrows d d') :
    DataGrows base
      (decidePreparedFastWith checker policy hash before command facts base build).2 := by
  unfold decidePreparedFastWith
  dsimp only
  split
  · exact dataGrows_refl base
  · split
    · exact dataGrows_refl base
    · rename_i data built
      dsimp only
      split
      · exact buildGrows _ _ _ _ built
      · exact dataGrows_refl base

/-- The driver's prepared batch loop: its data only grows from the batch's base. -/
theorem preparedLoopWith_grows {ρ ε : Type} {checker : ConstructionChecker} {policy : OwnerPolicy}
    {hash : Hash} {before : State} {now : Nat} {base : CandidateData}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {build : State → CandidateData → State → Result → Except ReadError CandidateData}
    (buildGrows : ∀ st d next res d', build st d next res = .ok d' → DataGrows d d') :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (batch : PreparedBatch), DataGrows base data →
      Fvapi.Store.preparedLoopWith checker policy hash before now base parse build inputs state
        data remaining outcomes reads = .ok batch →
      DataGrows base batch.data
  | [], state, data, remaining, outcomes, reads, batch, grows, ran => by
    simp only [Fvapi.Store.preparedLoopWith, Except.ok.injEq] at ran
    subst ran
    dsimp only
    split
    · exact grows
    · exact dataGrows_refl base
  | input :: rest, state, data, remaining, outcomes, reads, batch, grows, ran => by
    simp only [Fvapi.Store.preparedLoopWith] at ran
    split at ran
    · cases ran
    · exact preparedLoopWith_grows buildGrows rest _ _ _ _ _ batch grows ran
    · exact preparedLoopWith_grows buildGrows rest _ _ _ _ _ batch
        (dataGrows_trans grows (decidePreparedFastWith_grows (buildGrows state))) ran

/-- The driver's pure batch (`decideBatchPreparedWith`): its candidate keeps the bytes + bindings
of the staged data it starts from. -/
theorem decideBatchPreparedWith_grows {ρ ε : Type} {checker : ConstructionChecker}
    {policy : OwnerPolicy} {hash : Hash} {before : State} {now : Nat} {entropy : List Entropy}
    {base : CandidateData} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {build : State → CandidateData → State → Result → Except ReadError CandidateData}
    (buildGrows : ∀ st d next res d', build st d next res = .ok d' → DataGrows d d')
    {batch : PreparedBatch}
    (ran : decideBatchPreparedWith checker policy hash before now entropy base inputs parse build =
      .ok batch) : DataGrows base batch.data :=
  preparedLoopWith_grows buildGrows inputs before base entropy [] [] batch (dataGrows_refl base) ran

end Grows

section Valid

open FvapiSpec.StoreModel in
/-- One accepted production decision keeps the reviewed state valid (decide = the reviewed
`PublicDecision` under the owner bridge; the reviewed apply preserves validity with no policy
law: `applyPreservesWithoutLaws`). Premise = the owner bridge alone. -/
theorem decide_valid (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {hash : Hash} {input : CheckedInput} {effect : Effect}
    (decided : (Fvapi.Store.decide implementation hash input).outcome = .ok effect)
    (valid : (toState input.before).Valid) (factsValid : (toFacts input.facts).Valid) :
    (toState effect.state).Valid := by
  have exact := (FvapiProof.Store.Model.decideExactOfPrivateApply implementation policy
    (FvapiProof.Store.Model.privateApplyExact implementation policy bridge) hash input valid
    factsValid (FvapiProof.Store.Model.decisionOutcome
      (Fvapi.Store.decide implementation hash input).outcome)
    ((Fvapi.Store.decide implementation hash input).reads.map
      FvapiSpec.Store.Formats.Convert.key)).mp rfl
  rw [decided] at exact
  simp only [FvapiProof.Store.Model.decisionOutcome, Except.mapError, Except.map] at exact
  cases exact with
  | effect applied _ _ =>
    exact FvapiProof.Store.Model.applyPreservesWithoutLaws policy _ _ _ _ _ valid factsValid
      applied

open FvapiSpec.StoreModel in
/-- An accepted decision had valid facts (typedProposal's first guard). -/
theorem decide_factsValid {implementation : Fvapi.Store.OwnerPolicy} {hash : Hash}
    {input : CheckedInput} {effect : Effect}
    (decided : (Fvapi.Store.decide implementation hash input).outcome = .ok effect) :
    (toFacts input.facts).Valid := by
  rw [← FvapiProof.Store.Model.factsValidExact]
  apply Classical.byContradiction
  intro invalid
  have rejected := FvapiProof.Store.Model.typedInvalid implementation input.before input.command
    input.facts (Or.inl invalid)
  rw [FvapiProof.Store.Model.decideSemanticError implementation hash input .invalid _ rejected]
    at decided
  cases decided

open FvapiSpec.StoreModel in
/-- `decide_valid` without the facts premise: an accepted decision's facts are valid. -/
theorem decide_valid' (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {hash : Hash} {input : CheckedInput} {effect : Effect}
    (decided : (Fvapi.Store.decide implementation hash input).outcome = .ok effect)
    (valid : (toState input.before).Valid) : (toState effect.state).Valid :=
  decide_valid implementation policy bridge decided valid (decide_factsValid decided)

/-- An accepted decision's new authority roots pass the meaning check over its input's
bindings (the construction check), its effect state = its typed proposal. -/
theorem decide_meaning {implementation : Fvapi.Store.OwnerPolicy} {hash : Hash}
    {input : CheckedInput} {effect : Effect}
    (decided : (Fvapi.Store.decide implementation hash input).outcome = .ok effect) :
    ∃ world, ((effect.state.authority.drop input.before.authority.length).flatMap
      Event.roots).all (logicalMeaning effect.state input.address world) = true := by
  unfold Fvapi.Store.decide Fvapi.Store.checkedWith at decided
  cases computed : Fvapi.Store.typedProposal implementation input.before input.command
      input.facts with
  | mk proposal tail =>
    rcases tail with ⟨result, remaining⟩
    simp only [computed] at decided
    cases result with
    | error e => cases decided
    | ok result =>
      simp only at decided
      cases visited : visitList hash input.objects [] (candidateRoots input proposal) with
      | mk loaded reads =>
        cases loaded with
        | error e => simp [visited] at decided
        | ok cache =>
          simp only [visited] at decided
          split at decided
          · rename_i checked
            simp only [Except.ok.injEq] at decided
            subst decided
            have valid := (constructionValid_iff hash input proposal cache).mp checked
            unfold ConstructionValid at valid
            split at valid
            · exact valid.elim
            · exact ⟨_, valid.2.1⟩
          · cases decided

/-- SW-K7: an accepted decision passed the full delivery check over its input's bindings (the
construction check's delivery conjunct), its effect state = its typed proposal. -/
theorem decide_delivery {implementation : Fvapi.Store.OwnerPolicy} {hash : Hash}
    {input : CheckedInput} {effect : Effect}
    (decided : (Fvapi.Store.decide implementation hash input).outcome = .ok effect) :
    deliveryEventsExact effect.state input.address = true := by
  unfold Fvapi.Store.decide Fvapi.Store.checkedWith at decided
  cases computed : Fvapi.Store.typedProposal implementation input.before input.command
      input.facts with
  | mk proposal tail =>
    rcases tail with ⟨result, remaining⟩
    simp only [computed] at decided
    cases result with
    | error e => cases decided
    | ok result =>
      simp only at decided
      cases visited : visitList hash input.objects [] (candidateRoots input proposal) with
      | mk loaded reads =>
        cases loaded with
        | error e => simp [visited] at decided
        | ok cache =>
          simp only [visited] at decided
          split at decided
          · rename_i checked
            simp only [Except.ok.injEq] at decided
            subst decided
            have valid := (constructionValid_iff hash input proposal cache).mp checked
            unfold ConstructionValid at valid
            split at valid
            · exact valid.elim
            · exact valid.2.2.1
          · cases decided

end Valid

section Growth

theorem grows_refl (s : State) : Grows s s :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem grows_trans {a b c : State} (first : Grows a b) (second : Grows b c) : Grows a c :=
  ⟨first.entries.trans second.entries, first.revisions.trans second.revisions,
    first.origins.trans second.origins⟩

theorem extend_grows (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    Grows s (extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [extend, FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany]
    exact List.prefix_append _ _

theorem propose_grows {s : State} {c : Command} {facts : Facts} {ids : Selection}
    {next : State} {r : Result} (ok : Fvapi.Store.propose s c facts ids = .ok (next, r)) :
    Grows s next := by
  simp only [Fvapi.Store.propose] at ok
  repeat' (first
    | split at ok
    | (obtain ⟨_, -, ok⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ok))
  all_goals (try simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok)
  all_goals (try obtain ⟨rfl, -⟩ := ok)
  all_goals first
    | exact grows_refl _
    | exact extend_grows ..
    | (split <;> first | exact grows_refl _ | exact extend_grows ..)
    | cases ok

/-- Every typed proposal (accepted or rejected) grows its state's entries, revisions, origins. -/
theorem typedProposal_grows (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) : Grows state (Fvapi.Store.typedProposal policy state command facts).1 := by
  simp only [Fvapi.Store.typedProposal, Id.run]
  repeat' split
  all_goals first
    | exact grows_refl _
    | exact propose_grows ‹Fvapi.Store.propose _ _ _ _ = Except.ok _›

/-- An accepted decision's effect state = its typed proposal (so it grows the input state). -/
theorem decide_grows {implementation : Fvapi.Store.OwnerPolicy} {hash : Hash}
    {input : CheckedInput} {effect : Effect}
    (decided : (Fvapi.Store.decide implementation hash input).outcome = .ok effect) :
    Grows input.before effect.state := by
  have grows := typedProposal_grows implementation input.before input.command input.facts
  unfold Fvapi.Store.decide Fvapi.Store.checkedWith at decided
  cases computed : Fvapi.Store.typedProposal implementation input.before input.command
      input.facts with
  | mk proposal tail =>
    rcases tail with ⟨result, remaining⟩
    rw [computed] at grows
    simp only [computed] at decided
    cases result with
    | error e => cases decided
    | ok result =>
      simp only at decided
      cases visited : visitList hash input.objects [] (candidateRoots input proposal) with
      | mk loaded reads =>
        cases loaded with
        | error e => simp [visited] at decided
        | ok cache =>
          simp only [visited] at decided
          split at decided
          · simp only [Except.ok.injEq] at decided
            subst decided
            exact grows
          · cases decided

end Growth

section Loop

/-- An accepted decision's effect state = its typed proposal (authority + revisions extended). -/
theorem decide_extends {implementation : Fvapi.Store.OwnerPolicy} {hash : Hash}
    {input : CheckedInput} {effect : Effect}
    (decided : (Fvapi.Store.decide implementation hash input).outcome = .ok effect) :
    FvapiProof.Store.N6Index.Extends input.before effect.state := by
  have grows := FvapiProof.Store.N6Chain.typedProposal_extends implementation input.before
    input.command input.facts
  unfold Fvapi.Store.decide Fvapi.Store.checkedWith at decided
  cases computed : Fvapi.Store.typedProposal implementation input.before input.command
      input.facts with
  | mk proposal tail =>
    rcases tail with ⟨result, remaining⟩
    rw [computed] at grows
    simp only [computed] at decided
    cases result with
    | error e => cases decided
    | ok result =>
      simp only at decided
      cases visited : visitList hash input.objects [] (candidateRoots input proposal) with
      | mk loaded reads =>
        cases loaded with
        | error e => simp [visited] at decided
        | ok cache =>
          simp only [visited] at decided
          split at decided
          · simp only [Except.ok.injEq] at decided
            subst decided
            exact grows
          · cases decided

/-- A frozen prepared decision: accepted ⇒ its data is the base or a build of it, and `decide`
over that data's bindings + objects accepted; refused ⇒ the base. -/
theorem decidePrepared_ok {policy : OwnerPolicy} {hash : Hash} {before : State}
    {command : Command} {facts : Facts} {base : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData} {effect : Effect}
    (ok : (decidePrepared policy hash before command facts base build).1.outcome = .ok effect) :
    ((decidePrepared policy hash before command facts base build).2 = base ∨
      ∃ p r, build base p r = .ok (decidePrepared policy hash before command facts base build).2) ∧
    (Fvapi.Store.decide policy hash ⟨before, command, facts,
      (decidePrepared policy hash before command facts base build).2.address,
      (decidePrepared policy hash before command facts base build).2.observe⟩).outcome =
      .ok effect := by
  unfold decidePrepared at ok ⊢
  cases computed : Fvapi.Store.typedProposal policy before command facts with
  | mk proposal tail =>
    rcases tail with ⟨result, remaining⟩
    simp only [computed] at ok ⊢
    cases result with
    | error e => exact ⟨Or.inl rfl, ok⟩
    | ok result =>
      simp only at ok ⊢
      cases built : build base proposal result with
      | error e =>
        simp only [built] at ok
        cases ok
      | ok data =>
        simp only [built] at ok ⊢
        by_cases accepted : (Fvapi.Store.decide policy hash
            ⟨before, command, facts, data.address, data.observe⟩).outcome.isOk
        · simp only [accepted, ↓reduceIte]
          exact ⟨Or.inr ⟨_, _, built⟩, ok⟩
        · rw [ok] at accepted
          cases accepted rfl

theorem decidePrepared_refused {policy : OwnerPolicy} {hash : Hash} {before : State}
    {command : Command} {facts : Facts} {base : CandidateData}
    {build : CandidateData → State → Result → Except ReadError CandidateData}
    (refused : ∀ effect,
      (decidePrepared policy hash before command facts base build).1.outcome ≠ .ok effect) :
    (decidePrepared policy hash before command facts base build).2 = base := by
  unfold decidePrepared at refused ⊢
  cases computed : Fvapi.Store.typedProposal policy before command facts with
  | mk proposal tail =>
    rcases tail with ⟨result, remaining⟩
    simp only [computed] at refused ⊢
    cases result with
    | error e => rfl
    | ok result =>
      simp only at refused ⊢
      cases built : build base proposal result with
      | error e => rfl
      | ok data =>
        simp only [built] at refused
        simp only
        cases decided : (Fvapi.Store.decide policy hash
            ⟨before, command, facts, data.address, data.observe⟩).outcome with
        | error e => simp [Except.isOk, Except.toBool]
        | ok effect => exact absurd decided (refused effect)

/-- Every root of the state's authority is bound in `data` (the event encoder reads them all). -/
def RootsBound (state : State) (data : CandidateData) : Prop :=
  ∀ l ∈ state.authority.flatMap Event.roots, BoundIn data l

theorem rootsBound_keeps {state : State} {data data' : CandidateData}
    (bound : RootsBound state data) (grows : DataGrows data data') : RootsBound state data' :=
  fun l member => boundIn_keeps grows.2 (bound l member)

open FvapiSpec.StoreModel in
/-- A passed meaning check on an authority root of a valid state reads a non-generation ref: a
record of the root's kind, or (descriptor) a challenge/verification-profile ref (`State.Valid`). -/
theorem meaning_bound {state : State} {address : AddressMap} {world : World} {l : LogicalRef}
    (valid : (toState state).Valid) (ok : logicalMeaning state address world l = true) :
    (address l).kind ≠ .generation := by
  unfold logicalMeaning at ok
  dsimp only at ok
  split at ok
  · cases ok
  · unfold meaning at ok
    split at ok
    · cases ok
    · cases l
      case descriptor =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, descriptors, _⟩ := valid
        have member := List.mem_map_of_mem (f := toAnyRecordRef)
          ((FvapiProof.Store.Hist.mem_toList _ _).mpr ok.1.2)
        have kindIn := (descriptors _ (by simpa only [toState, chron_eq] using member)).2
        intro bad
        simp only [toAnyRecordRef] at kindIn
        rw [bad] at kindIn
        exact absurd kindIn (by decide)
      all_goals
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        intro bad
        exact absurd (bad.symm.trans ok.1) (by decide)

open FvapiSpec.StoreModel in
/-- An accepted decision over `data`'s bindings keeps every authority root bound: its new roots
pass the meaning check over `data`'s bindings in the valid next state. -/
theorem decide_rootsBound {implementation : Fvapi.Store.OwnerPolicy} {hash : Hash}
    {before : State} {command : Command} {facts : Facts} {data : CandidateData} {effect : Effect}
    (decided : (Fvapi.Store.decide implementation hash
      ⟨before, command, facts, data.address, data.observe⟩).outcome = .ok effect)
    (valid : (toState effect.state).Valid) (bound : RootsBound before data) :
    RootsBound effect.state data := by
  have ext := decide_extends decided
  obtain ⟨world, meanings⟩ := decide_meaning decided
  intro l member
  simp only [FvapiProof.Store.Hist.flatMap_eq] at member bound
  obtain ⟨rest, restIs⟩ := ext.1
  dsimp only at restIs meanings
  rw [← restIs, List.flatMap_append, List.mem_append] at member
  rcases member with old | new
  · exact bound l (by simpa using old)
  · have dropIs : effect.state.authority.drop before.authority.length = rest := by
      simp only [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← restIs,
        List.drop_left]
    rw [dropIs] at meanings
    exact FvapiProof.Store.K2CleanStartup.bound_of_kind
      (meaning_bound valid (List.all_eq_true.mp meanings l new))

open FvapiSpec.StoreModel in
/-- The frozen prepared batch loop keeps the state valid, every authority root bound in its data
(`RootsBound`), its data growing from the base, its state growing from the batch's base state. -/
theorem preparedLoop_inv (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {ρ ε : Type} {hash : Hash} {before : State} {now : Nat}
    {base : CandidateData}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {build : State → CandidateData → State → Result → Except ReadError CandidateData}
    (buildGrows : ∀ st d next res d', build st d next res = .ok d' → DataGrows d d')
    (beforeValid : (toState before).Valid) (beforeBound : RootsBound before base) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (batch : PreparedBatch),
      (toState state).Valid → RootsBound state data → DataGrows base data → Grows before state →
      Fvapi.Store.preparedLoop implementation hash before now base parse build inputs state data
        remaining outcomes reads = .ok batch →
      (toState batch.state).Valid ∧ RootsBound batch.state batch.data ∧
        DataGrows base batch.data ∧ Grows before batch.state
  | [], state, data, remaining, outcomes, reads, batch, valid, bound, grows, prefixes, ran => by
    simp only [Fvapi.Store.preparedLoop, Except.ok.injEq] at ran
    subst ran
    unfold Fvapi.Store.finalizeOutcomes
    dsimp only
    by_cases noOps : state.counters.operation = before.counters.operation
    · simp only [noOps, ↓reduceIte]
      exact ⟨beforeValid, rootsBound_keeps beforeBound grows, grows, grows_refl before⟩
    · simp only [noOps, ↓reduceIte]
      by_cases room : before.generation < maxNumber
      · simp only [room, ↓reduceIte]
        refine ⟨?_, bound, grows, ⟨prefixes.entries, prefixes.revisions, prefixes.origins⟩⟩
        have same : FvapiSpec.Store.maxNumber = maxNumber := rfl
        have bumped := FvapiProof.Store.Model.validGeneration valid (before.generation + 1)
          (by omega)
        simpa [toState] using bumped
      · simp only [room, ↓reduceIte]
        have ne : ¬ before.counters.operation = state.counters.operation := fun h => noOps h.symm
        simp only [ne, ↓reduceIte]
        exact ⟨beforeValid, beforeBound, dataGrows_refl base, grows_refl before⟩
  | input :: rest, state, data, remaining, outcomes, reads, batch, valid, bound, grows, prefixes,
      ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    split at ran
    · cases ran
    · exact preparedLoop_inv implementation policy bridge buildGrows beforeValid beforeBound
        rest _ _ _ _ _ batch valid bound grows prefixes ran
    · rename_i command _
      by_cases accepted : ∃ effect, (decidePrepared implementation hash state command
          ⟨now, remaining⟩ data (build state)).1.outcome = .ok effect
      · obtain ⟨effect, ok⟩ := accepted
        obtain ⟨dataIs, decided⟩ := decidePrepared_ok ok
        have dataGrows : DataGrows data (decidePrepared implementation hash state command
            ⟨now, remaining⟩ data (build state)).2 := by
          rcases dataIs with same | ⟨p, r, built⟩
          · rw [same]
            exact dataGrows_refl data
          · exact buildGrows state data p r _ built
        rw [ok] at ran
        refine preparedLoop_inv implementation policy bridge buildGrows beforeValid
          beforeBound rest _ _ _ _ _ batch ?_ ?_ (dataGrows_trans grows dataGrows) ?_ ran
        · exact decide_valid' implementation policy bridge decided valid
        · exact decide_rootsBound decided (decide_valid' implementation policy bridge decided valid)
            (rootsBound_keeps bound dataGrows)
        · exact grows_trans prefixes (decide_grows decided)
      · have refused : ∀ effect, (decidePrepared implementation hash state command
            ⟨now, remaining⟩ data (build state)).1.outcome ≠ .ok effect :=
          fun effect same => accepted ⟨effect, same⟩
        have kept := decidePrepared_refused refused
        cases outcome : (decidePrepared implementation hash state command ⟨now, remaining⟩ data
            (build state)).1.outcome with
        | ok effect => exact absurd outcome (refused effect)
        | error e =>
          rw [outcome] at ran
          rw [kept] at ran
          exact preparedLoop_inv implementation policy bridge buildGrows beforeValid
            beforeBound rest _ _ _ _ _ batch valid bound grows prefixes ran

open FvapiSpec.StoreModel in
/-- A valid state's authority roots bound in `data` (`RootsBound`) ⇒ every index item's refs bound
(each is an entry, origin or row root). -/
theorem indexBound_of_roots {state : State} {data : CandidateData}
    (valid : (toState state).Valid) (bound : RootsBound state data) : IndexBound state data := by
  intro kind item member l inRefs
  have named := FvapiProof.Store.K2CleanStartup.item_refs_named state kind
    ((mem_index state kind item).mp member) inRefs
  exact bound l (FvapiProof.Store.K2CleanStartup.named_root valid named)

open FvapiSpec.StoreModel in
/-- The frozen prepared batch (`decideBatchPrepared` over `prepareRecords`): from a valid state
whose authority roots are all bound in staged data (`RootsBound`), the batch grows the state, is
valid, keeps the staged bytes + bindings, and has its index items' refs + roots bound. -/
theorem frozenBatch_premises (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {ρ ε : Type} {before : State} {staged : CandidateData} {hash : Hash}
    {now : Nat} {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {readHead : HeadReader} {founder : String} {batch : PreparedBatch}
    (valid : (toState before).Valid) (bound : RootsBound before staged)
    (ran : decideBatchPrepared implementation hash before now entropy staged inputs parse
      (prepareRecords readHead founder hash) = .ok batch) :
    Grows before batch.state ∧ (toState batch.state).Valid ∧ DataGrows staged batch.data ∧
      IndexBound batch.state batch.data ∧ RootsBound batch.state batch.data := by
  unfold decideBatchPrepared at ran
  obtain ⟨batchValid, batchBound, dataGrows, prefixes⟩ := preparedLoop_inv implementation policy
    bridge (fun _ _ _ _ _ built => prepareRecords_grows built) valid bound inputs before
    staged entropy [] [] batch valid bound (dataGrows_refl staged) (grows_refl _) ran
  exact ⟨prefixes, batchValid, dataGrows, indexBound_of_roots batchValid batchBound, batchBound⟩

open FvapiSpec.StoreModel FvapiProof.Store.N6Index in
/-- The driver's pure batch (`DevRuntime.batch`, `decideBatchPreparedWith` over the root's indexed
checker + builder) = the frozen batch (N6), so from a root with exact gens/rows sidecars, a valid
state whose authority roots are all bound in its data, and staged data growing from the root's
data, the prepared batch gives `sealBatchChunks_clean`'s Grows/Valid/Keeps/LogicalKeeps/IndexBound
premises (+ RootsBound). -/
theorem driverBatch_premises (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {ρ ε : Type} {root : SealedRoot} {staged : CandidateData} {hash : Hash}
    {now : Nat} {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {founder : String} {batch : PreparedBatch}
    (genExact : GenExact root.gens root.state) (rowExact : RowExact root.rows root.state)
    (valid : (toState root.state).Valid) (bound : RootsBound root.state root.data)
    (stagedGrows : DataGrows root.data staged)
    (ran : decideBatchPreparedWith (constructionValidIdx root.gens root.rows root.state)
      implementation hash root.state now entropy staged inputs parse
      (prepareRecordsIdx root.gens root.rows root.state founder hash) = .ok batch) :
    Grows root.state batch.state ∧ (toState batch.state).Valid ∧ Keeps root.data batch.data ∧
      LogicalKeeps root.data batch.data ∧ IndexBound batch.state batch.data ∧
      RootsBound batch.state batch.data := by
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedWith_eq genExact rowExact] at ran
  obtain ⟨prefixes, batchValid, dataGrows, indexBound, batchBound⟩ := frozenBatch_premises
    implementation policy bridge valid (rootsBound_keeps bound stagedGrows) ran
  have whole := dataGrows_trans stagedGrows dataGrows
  exact ⟨prefixes, batchValid, whole.1, whole.2, indexBound, batchBound⟩

open FvapiSpec.StoreModel FvapiProof.Store.N6Index in
/-- The model's batch (`DevRuntime.batchEvaluation`: the demand program over the root's indexed
checker + builder) run over a valid tape = the frozen batch over that tape (N6 program equality +
`decideBatchPreparedDemand_run`), so its demand batch has the same seal premises. -/
theorem demandBatch_premises (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {ρ ε : Type} {root : SealedRoot} {staged : CandidateData} {hash : Hash}
    {now : Nat} {ids tape rest : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {founder : String} {batch : DemandBatch}
    (genExact : GenExact root.gens root.state) (rowExact : RowExact root.rows root.state)
    (valid : (toState root.state).Valid) (bound : RootsBound root.state root.data)
    (stagedGrows : DataGrows root.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx root.gens root.rows root.state)
      implementation hash root.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx root.gens root.rows root.state founder hash)).run tape =
        (.ok batch, rest)) :
    Grows root.state batch.state ∧ (toState batch.state).Valid ∧ Keeps root.data batch.data ∧
      LogicalKeeps root.data batch.data ∧ IndexBound batch.state batch.data ∧
      RootsBound batch.state batch.data := by
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedDemandWith_eq genExact rowExact] at ran
  have agree := FvapiProof.Store.ModelDemand.decideBatchPreparedDemand_run implementation hash
    root.state now ids tape staged inputs parse (prepareRecords historyHead? founder hash) hids
    htape
  rw [ran] at agree
  cases frozen : decideBatchPrepared implementation hash root.state now tape staged inputs parse
      (prepareRecords historyHead? founder hash) with
  | error e =>
    rw [frozen] at agree
    exact agree.elim
  | ok prepared =>
    rw [frozen] at agree
    obtain ⟨stateIs, dataIs, -, -, -⟩ := agree
    obtain ⟨prefixes, batchValid, dataGrows, indexBound, batchBound⟩ := frozenBatch_premises
      implementation policy bridge valid (rootsBound_keeps bound stagedGrows) frozen
    have whole := dataGrows_trans stagedGrows dataGrows
    rw [stateIs, dataIs]
    exact ⟨prefixes, batchValid, whole.1, whole.2, indexBound, batchBound⟩

end Loop

section Step

open FvapiSpec.StoreModel FvapiProof.Store.N6Index FvapiProof.Store.N4Spine
  FvapiProof.Store.LiveExact

/-- An exact tail under `a`'s encoder stays exact under the encoder of data whose bindings grow
from `a`, once every authority root is bound in `a`. -/
theorem tailExact_keeps {a b : CandidateData} {s : State} {view : IndexView}
    (keeps : LogicalKeeps a b) (bound : RootsBound s a)
    (exact : FvapiProof.Store.TierB.TailExact (eventValue a.address) s view) :
    FvapiProof.Store.TierB.TailExact (eventValue b.address) s view := by
  obtain ⟨le, count, bytes⟩ := exact
  refine ⟨le, count, ?_⟩
  rw [bytes]
  unfold tailBytes
  congr 1
  refine List.map_congr_left fun e member => ?_
  have inAuthority : e ∈ s.authority.toList := List.mem_of_mem_drop member
  have rootsBound : ∀ l ∈ e.roots, BoundIn a l := fun l lin => bound l (by
    rw [FvapiProof.Store.Hist.flatMap_eq]
    exact List.mem_flatMap.mpr ⟨e, inAuthority, lin⟩)
  rw [eventValue_keeps keeps rootsBound]

/-- A successful startup `view` check: the view's tail = the exact uncovered authority suffix
under the opened data's encoder (`Startup.lean` view's first guard). -/
theorem view_tail {limits : Limits} {state : State} {data : CandidateData} {world : World}
    {kind : IndexKind} {value : Fvapi.Json.Value} {v : IndexView}
    (ran : Fvapi.Store.Startup.view limits state data world kind value = .ok v) :
    FvapiProof.Store.TierB.TailExact (eventValue data.address) state v := by
  unfold Fvapi.Store.Startup.view at ran
  obtain ⟨guard, ran⟩ := FvapiProof.Store.StartupSound.guard_ok ran
  obtain ⟨le, count, bytes, -, -⟩ := Decidable.of_not_not guard
  have fields : v.covered = numberAt value "covered_operation" ∧
      v.tailCount = numberAt value "tail_count" ∧ v.tailBytes = numberAt value "tail_bytes" := by
    cases checkpointAt : member value "checkpoint" with
    | none =>
      simp only [checkpointAt] at ran
      split at ran
      · simp only [pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        exact ⟨rfl, rfl, rfl⟩
      · simp [Fvapi.Store.Startup.graph] at ran
    | some reference =>
      simp only [checkpointAt] at ran
      obtain ⟨_, -, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
      obtain ⟨-, ran⟩ := FvapiProof.Store.StartupSound.guard_ok ran
      obtain ⟨_, -, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
      obtain ⟨_, -, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
      obtain ⟨⟨⟩, -, ran⟩ := FvapiProof.Store.StartupSound.bind_ok.mp ran
      simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨covered, tailCount, tailBytes'⟩ := fields
  unfold FvapiProof.Store.TierB.TailExact
  rw [covered, tailCount, tailBytes', ← FvapiProof.Store.Hist.drop_eq]
  exact ⟨le, count, bytes⟩

/-- Both startup routes: every view of the opened root holds the exact uncovered authority suffix
under the opened data's encoder. -/
theorem startup_tails {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) (kind : IndexKind) :
    FvapiProof.Store.TierB.TailExact (eventValue sealed.data.address) sealed.state
      (sealed.layout.views.get kind) := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  exact view_tail ((FvapiProof.Store.K2Startup.reconstruct_chunks recon).2 kind)

open FvapiSpec.StoreModel in
/-- SW-K7: the delivery check reads its bindings through the state's audit + answer roots alone:
growing bindings keep its verdict over a valid state whose roots are bound. -/
theorem delivery_keeps {s : State} {a b : CandidateData} (valid : (toState s).Valid)
    (bound : RootsBound s a) (keeps : LogicalKeeps a b) :
    deliveryEventsExact s b.address = deliveryEventsExact s a.address := by
  apply FvapiProof.Store.K7Step.exact_congr
  · intro x hx
    obtain ⟨e, he, hr⟩ := FvapiProof.Store.K7Step.audit_rooted valid hx
    exact FvapiProof.Store.F2Authority.address_keeps keeps (bound _ (by
      simp only [FvapiProof.Store.Hist.flatMap_eq]
      exact List.mem_flatMap.mpr ⟨e, he, hr⟩))
  · intro n hn
    obtain ⟨e, he, hr⟩ := FvapiProof.Store.K7Step.answer_rooted valid hn
    exact FvapiProof.Store.F2Authority.address_keeps keeps (bound _ (by
      simp only [FvapiProof.Store.Hist.flatMap_eq]
      exact List.mem_flatMap.mpr ⟨e, he, hr⟩))

theorem delivery_generation (s : State) (g : Nat) (address : AddressMap) :
    deliveryEventsExact { s with generation := g } address = deliveryEventsExact s address := rfl

open FvapiSpec.StoreModel in
/-- SW-K7: the frozen prepared batch keeps the delivery invariant over its data's bindings: an
accepted command passed the full check over its post-build bindings (`decide_delivery`), a refusal
keeps state + data, finalization keeps the checked histories (generation bump) or returns the base
state with grown or base data. -/
theorem preparedLoop_delivery (implementation : Fvapi.Store.OwnerPolicy)
    {ρ ε : Type} {hash : Hash} {before : State} {now : Nat} {base : CandidateData}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {build : State → CandidateData → State → Result → Except ReadError CandidateData}
    (buildGrows : ∀ st d next res d', build st d next res = .ok d' → DataGrows d d')
    (beforeValid : (toState before).Valid) (beforeBound : RootsBound before base)
    (baseInv : deliveryEventsExact before base.address = true) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (batch : PreparedBatch),
      DataGrows base data → deliveryEventsExact state data.address = true →
      Fvapi.Store.preparedLoop implementation hash before now base parse build inputs state data
        remaining outcomes reads = .ok batch →
      deliveryEventsExact batch.state batch.data.address = true
  | [], state, data, remaining, outcomes, reads, batch, grows, inv, ran => by
    simp only [Fvapi.Store.preparedLoop, Except.ok.injEq] at ran
    subst ran
    unfold Fvapi.Store.finalizeOutcomes
    dsimp only
    by_cases noOps : state.counters.operation = before.counters.operation
    · simp only [noOps, ↓reduceIte]
      rw [delivery_keeps beforeValid beforeBound grows.2]
      exact baseInv
    · simp only [noOps, ↓reduceIte]
      by_cases room : before.generation < maxNumber
      · simp only [room, ↓reduceIte, delivery_generation]
        exact inv
      · simp only [room, ↓reduceIte]
        have ne : ¬ before.counters.operation = state.counters.operation := fun h => noOps h.symm
        simp only [ne, ↓reduceIte]
        exact baseInv
  | input :: rest, state, data, remaining, outcomes, reads, batch, grows, inv, ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    split at ran
    · cases ran
    · exact preparedLoop_delivery implementation buildGrows beforeValid beforeBound baseInv
        rest _ _ _ _ _ batch grows inv ran
    · rename_i command _
      by_cases accepted : ∃ effect, (decidePrepared implementation hash state command
          ⟨now, remaining⟩ data (build state)).1.outcome = .ok effect
      · obtain ⟨effect, ok⟩ := accepted
        obtain ⟨dataIs, decided⟩ := decidePrepared_ok ok
        have dataGrows : DataGrows data (decidePrepared implementation hash state command
            ⟨now, remaining⟩ data (build state)).2 := by
          rcases dataIs with same | ⟨p, r, built⟩
          · rw [same]
            exact dataGrows_refl data
          · exact buildGrows state data p r _ built
        have next := decide_delivery decided
        dsimp only at next
        rw [ok] at ran
        exact preparedLoop_delivery implementation buildGrows beforeValid beforeBound baseInv
          rest _ _ _ _ _ batch (dataGrows_trans grows dataGrows) next ran
      · have refused : ∀ effect, (decidePrepared implementation hash state command
            ⟨now, remaining⟩ data (build state)).1.outcome ≠ .ok effect :=
          fun effect same => accepted ⟨effect, same⟩
        have kept := decidePrepared_refused refused
        cases outcome : (decidePrepared implementation hash state command ⟨now, remaining⟩ data
            (build state)).1.outcome with
        | ok effect => exact absurd outcome (refused effect)
        | error e =>
          rw [outcome] at ran
          rw [kept] at ran
          exact preparedLoop_delivery implementation buildGrows beforeValid beforeBound baseInv
            rest _ _ _ _ _ batch grows inv ran

open FvapiSpec.StoreModel in
/-- SW-K7: the frozen prepared batch from a valid state whose roots are bound in the staged data and
whose delivery invariant holds over its bindings ends with the invariant over its data. -/
theorem frozenBatch_delivery (implementation : Fvapi.Store.OwnerPolicy)
    {ρ ε : Type} {before : State} {staged : CandidateData} {hash : Hash}
    {now : Nat} {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {readHead : HeadReader} {founder : String} {batch : PreparedBatch}
    (valid : (toState before).Valid) (bound : RootsBound before staged)
    (inv : deliveryEventsExact before staged.address = true)
    (ran : decideBatchPrepared implementation hash before now entropy staged inputs parse
      (prepareRecords readHead founder hash) = .ok batch) :
    deliveryEventsExact batch.state batch.data.address = true := by
  unfold decideBatchPrepared at ran
  exact preparedLoop_delivery implementation (fun _ _ _ _ _ built => prepareRecords_grows built)
    valid bound inv inputs before staged entropy [] [] batch (dataGrows_refl staged) inv ran

open FvapiSpec.StoreModel FvapiProof.Store.N6Index in
/-- SW-K7: the driver's pure batch (indexed checker + builder) over staged data growing from an
installed root keeps the root's delivery invariant on its result. -/
theorem driverBatch_delivery (implementation : Fvapi.Store.OwnerPolicy)
    {ρ ε : Type} {root : SealedRoot} {staged : CandidateData} {hash : Hash}
    {now : Nat} {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {founder : String} {batch : PreparedBatch}
    (genExact : GenExact root.gens root.state) (rowExact : RowExact root.rows root.state)
    (valid : (toState root.state).Valid) (bound : RootsBound root.state root.data)
    (rootDelivery : deliveryEventsExact root.state root.data.address = true)
    (stagedGrows : DataGrows root.data staged)
    (ran : decideBatchPreparedWith (constructionValidIdx root.gens root.rows root.state)
      implementation hash root.state now entropy staged inputs parse
      (prepareRecordsIdx root.gens root.rows root.state founder hash) = .ok batch) :
    deliveryEventsExact batch.state batch.data.address = true := by
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedWith_eq genExact rowExact] at ran
  exact frozenBatch_delivery implementation valid (rootsBound_keeps bound stagedGrows)
    (by rw [delivery_keeps valid bound stagedGrows.2]; exact rootDelivery) ran

open FvapiSpec.StoreModel FvapiProof.Store.N6Index in
/-- SW-K7: the model's demand batch run over a valid tape keeps the root's delivery invariant on
its result (= the frozen batch over that tape). -/
theorem demandBatch_delivery (implementation : Fvapi.Store.OwnerPolicy)
    {ρ ε : Type} {root : SealedRoot} {staged : CandidateData} {hash : Hash}
    {now : Nat} {ids tape rest : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {founder : String} {batch : DemandBatch}
    (genExact : GenExact root.gens root.state) (rowExact : RowExact root.rows root.state)
    (valid : (toState root.state).Valid) (bound : RootsBound root.state root.data)
    (rootDelivery : deliveryEventsExact root.state root.data.address = true)
    (stagedGrows : DataGrows root.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx root.gens root.rows root.state)
      implementation hash root.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx root.gens root.rows root.state founder hash)).run tape =
        (.ok batch, rest)) :
    deliveryEventsExact batch.state batch.data.address = true := by
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedDemandWith_eq genExact rowExact] at ran
  have agree := FvapiProof.Store.ModelDemand.decideBatchPreparedDemand_run implementation hash
    root.state now ids tape staged inputs parse (prepareRecords historyHead? founder hash) hids
    htape
  rw [ran] at agree
  cases frozen : decideBatchPrepared implementation hash root.state now tape staged inputs parse
      (prepareRecords historyHead? founder hash) with
  | error e =>
    rw [frozen] at agree
    exact agree.elim
  | ok prepared =>
    rw [frozen] at agree
    obtain ⟨stateIs, dataIs, -, -, -⟩ := agree
    rw [stateIs, dataIs]
    exact frozenBatch_delivery implementation valid (rootsBound_keeps bound stagedGrows)
      (by rw [delivery_keeps valid bound stagedGrows.2]; exact rootDelivery) frozen

/-- The writer-side invariant of an installed root: the reviewed state valid, the SW-K2 sidecars
exact + clean, every authority root bound in the root's data, the SW-N4 spine flags, the SW-K1
live set, the SW-N6a gens/rows sidecars exact, and each view's tail exact under the root's
encoder. -/
structure RootInvBase (root : SealedRoot) : Prop where
  valid : (toState root.state).Valid
  chunks : ChunksExact root.chunks root.state
  clean : CleanRefs root.state.founder sha256 root.chunks root.data
  roots : RootsBound root.state root.data
  spine : SpineInv root
  live : LiveExact sha256 root.data.observe root.live root.reference
  gens : GenExact root.gens root.state
  rows : RowExact root.rows root.state
  /-- Each kind's stored tail = the exact uncovered authority suffix under the root's own encoder
  (reviewer-26 V1: `viewsTailExact_chunks`' OLD-tail premise at the next seal). -/
  tails : ∀ kind, FvapiProof.Store.TierB.TailExact (eventValue root.data.address) root.state
    (root.layout.views.get kind)
  /-- F2 (reviewer-25 F2; reviewer-28 F2-a/F2-b): the generation at the root's reference names the
  cached authority head, which the production reader returns and which reads back the state's
  authority under the root's own bindings. -/
  authority : FvapiProof.Store.F2Authority.AuthorityStored root
  /-- SW-K2 covered provenance (K6; reviewer-26 V1's covered companion; reviewer-31 F1): the
  generation at the root's reference stores each kind's cached view, and that view's checkpoint
  is the stored covered partition read under the root's own state, world and bindings. -/
  covered : ∀ kind, FvapiProof.Store.K2Covered.ViewStored root kind
  /-- SW-K2 size cache (scientist-22 F1): every entry is witnessed by a stored chunk record of that
  digest + count (the shipped seal's clean-part counts are then exact). -/
  sizes : FvapiProof.Store.K2Sizes.SizesStored root.sizes root.data
  /-- SW-K7: the committed delivery invariant over the root's own bindings (the full
  `deliveryEventsExact`), which the shipped step checker carries from serial step to step. -/
  delivery : deliveryEventsExact root.state root.data.address = true

/-- The installed-root invariant: `RootInvBase` + the writer-only sidecars the shipped seal
`sealBatchPoints` adds over the inner seals (SW-A3 attempt positions, section A point sidecars +
their SW-A7 attempt facts, SW-A5's basis index with the state's committed groups)
exact for the root's state (genesis and both startup routes produce them too; the inner seal
theorems produce the base, which a sidecar update keeps: `rootInv_writer`). -/
structure RootInv (root : SealedRoot) : Prop extends RootInvBase root where
  /-- SW-K1 over the whole run: the root is one a frozen run stores, its `selected` list there =
  `frozenReads` of this root. -/
  run : FvapiProof.Store.FrozenRun.OnRun root
  positions : FvapiProof.Store.A3Positions.PositionsExact root.positions root.state
  points : FvapiProof.Store.A2Points.PointsExact root.points root.state
  facts : FvapiProof.Store.A7Facts.FactsExact root.points.facts root.state
  basis : FvapiProof.Store.A5Basis.BasisExact root.basisIdx root.state

/-- The driver's pure batch over an exact root extends the root's state (authority + revisions
prefixes). -/
theorem batch_extends {implementation : Fvapi.Store.OwnerPolicy} {ρ ε : Type}
    {before : SealedRoot} {staged : CandidateData} {now : Nat} {entropy : List Entropy}
    {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {batch : PreparedBatch} (gens : GenExact before.gens before.state)
    (rows : RowExact before.rows before.state)
    (ran : decideBatchPreparedWith (constructionValidIdx before.gens before.rows before.state)
      implementation sha256 before.state now entropy staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256) =
        .ok batch) :
    Extends before.state batch.state := by
  have frozen := ran
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedWith_eq gens rows] at frozen
  exact FvapiProof.Store.N6Seal.decideBatchPrepared_extends _ _ _ _ _ _ _ _ _ frozen

/-- The driver's pure batch over an exact root appends to the root's state (every history). -/
theorem batch_appends {implementation : Fvapi.Store.OwnerPolicy} {ρ ε : Type}
    {before : SealedRoot} {staged : CandidateData} {now : Nat} {entropy : List Entropy}
    {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {batch : PreparedBatch} (gens : GenExact before.gens before.state)
    (rows : RowExact before.rows before.state)
    (ran : decideBatchPreparedWith (constructionValidIdx before.gens before.rows before.state)
      implementation sha256 before.state now entropy staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256) =
        .ok batch) :
    FvapiProof.Store.SectionDelta.Appends before.state batch.state := by
  have frozen := ran
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedWith_eq gens rows] at frozen
  exact FvapiProof.Store.SectionDelta.decideBatchPrepared_appends _ _ _ _ _ _ _ _ _ frozen

/-- The driver's demand batch (a run over a valid tape with valid configured ids) over an exact
root extends the root's state. -/
theorem demand_extends {implementation : Fvapi.Store.OwnerPolicy} {ρ ε : Type}
    {before : SealedRoot} {staged : CandidateData} {now : Nat} {ids tape rest : List Entropy}
    {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {batch : DemandBatch} (gens : GenExact before.gens before.state)
    (rows : RowExact before.rows before.state)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx before.gens before.rows
      before.state) implementation sha256 before.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256)).run
        tape = (.ok batch, rest)) :
    Extends before.state batch.state := by
  have frozenRan := ran
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedDemandWith_eq gens rows] at frozenRan
  have agree := FvapiProof.Store.ModelDemand.decideBatchPreparedDemand_run implementation sha256
    before.state now ids tape staged inputs parse
    (prepareRecords historyHead? before.state.founder sha256) hids htape
  rw [frozenRan] at agree
  cases frozen : decideBatchPrepared implementation sha256 before.state now tape staged inputs
      parse (prepareRecords historyHead? before.state.founder sha256) with
  | error e =>
    rw [frozen] at agree
    exact agree.elim
  | ok prepared =>
    rw [frozen] at agree
    rw [agree.1]
    exact FvapiProof.Store.N6Seal.decideBatchPrepared_extends _ _ _ _ _ _ _ _ _ frozen

/-- The driver's demand batch (a run over a valid tape with valid configured ids) over an exact
root appends to the root's state (every history). -/
theorem demand_appends {implementation : Fvapi.Store.OwnerPolicy} {ρ ε : Type}
    {before : SealedRoot} {staged : CandidateData} {now : Nat} {ids tape rest : List Entropy}
    {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {batch : DemandBatch} (gens : GenExact before.gens before.state)
    (rows : RowExact before.rows before.state)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx before.gens before.rows
      before.state) implementation sha256 before.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256)).run
        tape = (.ok batch, rest)) :
    FvapiProof.Store.SectionDelta.Appends before.state batch.state := by
  have frozenRan := ran
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedDemandWith_eq gens rows] at frozenRan
  have agree := FvapiProof.Store.ModelDemand.decideBatchPreparedDemand_run implementation sha256
    before.state now ids tape staged inputs parse
    (prepareRecords historyHead? before.state.founder sha256) hids htape
  rw [frozenRan] at agree
  cases frozen : decideBatchPrepared implementation sha256 before.state now tape staged inputs
      parse (prepareRecords historyHead? before.state.founder sha256) with
  | error e =>
    rw [frozen] at agree
    exact agree.elim
  | ok prepared =>
    rw [frozen] at agree
    rw [agree.1]
    exact FvapiProof.Store.SectionDelta.decideBatchPrepared_appends _ _ _ _ _ _ _ _ _ frozen

/-- The driver's pure batch over an exact root: its state is the root's, or one NEW nonempty group
at the root's generation + 1 (SW-A5's seal premise). -/
theorem batch_sealShape {implementation : Fvapi.Store.OwnerPolicy} {ρ ε : Type}
    {before : SealedRoot} {staged : CandidateData} {now : Nat} {entropy : List Entropy}
    {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {batch : PreparedBatch} (gens : GenExact before.gens before.state)
    (rows : RowExact before.rows before.state)
    (ran : decideBatchPreparedWith (constructionValidIdx before.gens before.rows before.state)
      implementation sha256 before.state now entropy staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256) =
        .ok batch) :
    FvapiProof.Store.A5Basis.SealShape before.state batch.state := by
  have frozen := ran
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedWith_eq gens rows] at frozen
  exact FvapiProof.Store.A5Basis.decideBatchPrepared_sealShape _ _ _ _ _ _ _ _ _ frozen

/-- The driver's demand batch (a run over a valid tape with valid configured ids) over an exact
root: the root's state or one NEW nonempty group (SW-A5's seal premise). -/
theorem demand_sealShape {implementation : Fvapi.Store.OwnerPolicy} {ρ ε : Type}
    {before : SealedRoot} {staged : CandidateData} {now : Nat} {ids tape rest : List Entropy}
    {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {batch : DemandBatch} (gens : GenExact before.gens before.state)
    (rows : RowExact before.rows before.state)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx before.gens before.rows
      before.state) implementation sha256 before.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256)).run
        tape = (.ok batch, rest)) :
    FvapiProof.Store.A5Basis.SealShape before.state batch.state := by
  have frozenRan := ran
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedDemandWith_eq gens rows] at frozenRan
  have agree := FvapiProof.Store.ModelDemand.decideBatchPreparedDemand_run implementation sha256
    before.state now ids tape staged inputs parse
    (prepareRecords historyHead? before.state.founder sha256) hids htape
  rw [frozenRan] at agree
  cases frozen : decideBatchPrepared implementation sha256 before.state now tape staged inputs
      parse (prepareRecords historyHead? before.state.founder sha256) with
  | error e =>
    rw [frozen] at agree
    exact agree.elim
  | ok prepared =>
    rw [frozen] at agree
    rw [agree.1]
    exact FvapiProof.Store.A5Basis.decideBatchPrepared_sealShape _ _ _ _ _ _ _ _ _ frozen

/-- G4 step: the driver's pure batch over staged data growing from an installed root's data, then
the shipped seal under the root's founder, keeps the root invariant; the new root keeps the old
root's bytes + bindings and its founder, and each view's tail stays within the seal's limits (the
checkpoint trigger: a tail past a limit forces a crossing). Premises beyond the root = the owner
bridge (no policy law) and E-A28's SHA-256 output shape; the founder token comes from the root's
valid state. -/
theorem batch_seal_inv (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.Sha256Output32) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : PreparedBatch}
    (inv : RootInv before) (stagedGrows : DataGrows before.data staged)
    (ran : decideBatchPreparedWith (constructionValidIdx before.gens before.rows before.state)
      implementation sha256 before.state now entropy staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256) =
        .ok batch)
    (sealed : sealBatchChunks before.state.founder limits before batch.state batch.data clock =
      .ok root) :
    RootInvBase root ∧ DataGrows before.data root.data ∧ root.state.founder = before.state.founder ∧
      ∀ kind, (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
        (root.layout.views.get kind).tailBytes ≤ limits.tailBytes := by
  have callerValid := founder_token inv.valid
  obtain ⟨grown, valid, keeps, logical, indexBound, rootsBound⟩ := driverBatch_premises
    implementation policy bridge inv.gens inv.rows inv.valid inv.roots stagedGrows ran
  have extended := batch_extends inv.gens inv.rows ran
  have batchDelivery := driverBatch_delivery implementation inv.gens inv.rows inv.valid inv.roots
    inv.delivery stagedGrows ran
  obtain ⟨stateIs, founderIs, grownRoot⟩ := sealBatchChunks_root sealed
  have tails := fun kind => viewsTailExact_chunks
    (fun k => tailExact_keeps logical inv.roots (inv.tails k)) (operation_count inv.valid).symm
    extended.1 (operation_count valid) sealed kind
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    dataGrows_trans ⟨keeps, logical⟩ (dataGrows_of_grown grownRoot), founderIs,
    fun kind => (tails kind).2⟩
  · rw [stateIs]
    exact valid
  · exact sealBatchChunks_exact sealed inv.chunks grown valid
  · rw [founderIs]
    exact sealBatchChunks_clean sealed inv.chunks grown valid inv.clean keeps logical indexBound
  · rw [stateIs]
    exact rootsBound_keeps rootsBound (dataGrows_of_grown grownRoot)
  · exact sealBatchChunks_inv shape callerValid inv.spine keeps sealed
  · exact exact_seal_chunks shape callerValid inv.live inv.spine keeps sealed
  · exact (sealBatchChunks_n6 sealed inv.gens inv.rows extended).1
  · exact (sealBatchChunks_n6 sealed inv.gens inv.rows extended).2
  · intro kind
    rw [sealBatchChunks_address sealed]
    exact (tails kind).1
  · exact FvapiProof.Store.F2Seal.seal_authority shape callerValid inv.spine inv.authority keeps
      logical inv.roots extended.1 sealed
  · exact fun kind => FvapiProof.Store.K2Covered.seal_covered shape inv.covered inv.tails
      inv.valid valid grown extended.1 inv.chunks inv.clean inv.spine inv.authority inv.roots
      keeps logical indexBound sealed kind
  · rw [FvapiProof.Store.K2Sizes.sealBatchChunks_sizes sealed]
    exact FvapiProof.Store.K2Sizes.sizesStored_empty _
  · rw [stateIs, delivery_keeps valid rootsBound (dataGrows_of_grown grownRoot).2]
    exact batchDelivery

/-- G4 step, model backend: the demand batch (run over a valid tape with valid configured ids) +
the shipped seal under the root's founder keep the root invariant, the old root's bytes +
bindings and its founder, and each view's tail within the seal's limits. -/
theorem demand_seal_inv (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.Sha256Output32) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {ids tape rest : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : DemandBatch}
    (inv : RootInv before) (stagedGrows : DataGrows before.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx before.gens before.rows
      before.state) implementation sha256 before.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256)).run
        tape = (.ok batch, rest))
    (sealed : sealBatchChunks before.state.founder limits before batch.state batch.data clock =
      .ok root) :
    RootInvBase root ∧ DataGrows before.data root.data ∧ root.state.founder = before.state.founder ∧
      ∀ kind, (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
        (root.layout.views.get kind).tailBytes ≤ limits.tailBytes := by
  have callerValid := founder_token inv.valid
  obtain ⟨grown, valid, keeps, logical, indexBound, rootsBound⟩ := demandBatch_premises
    implementation policy bridge inv.gens inv.rows inv.valid inv.roots stagedGrows hids htape
    ran
  have extended := demand_extends inv.gens inv.rows hids htape ran
  have batchDelivery := demandBatch_delivery implementation inv.gens inv.rows inv.valid inv.roots
    inv.delivery stagedGrows hids htape ran
  obtain ⟨stateIs, founderIs, grownRoot⟩ := sealBatchChunks_root sealed
  have tails := fun kind => viewsTailExact_chunks
    (fun k => tailExact_keeps logical inv.roots (inv.tails k)) (operation_count inv.valid).symm
    extended.1 (operation_count valid) sealed kind
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    dataGrows_trans ⟨keeps, logical⟩ (dataGrows_of_grown grownRoot), founderIs,
    fun kind => (tails kind).2⟩
  · rw [stateIs]
    exact valid
  · exact sealBatchChunks_exact sealed inv.chunks grown valid
  · rw [founderIs]
    exact sealBatchChunks_clean sealed inv.chunks grown valid inv.clean keeps logical indexBound
  · rw [stateIs]
    exact rootsBound_keeps rootsBound (dataGrows_of_grown grownRoot)
  · exact sealBatchChunks_inv shape callerValid inv.spine keeps sealed
  · exact exact_seal_chunks shape callerValid inv.live inv.spine keeps sealed
  · exact (sealBatchChunks_n6 sealed inv.gens inv.rows extended).1
  · exact (sealBatchChunks_n6 sealed inv.gens inv.rows extended).2
  · intro kind
    rw [sealBatchChunks_address sealed]
    exact (tails kind).1
  · exact FvapiProof.Store.F2Seal.seal_authority shape callerValid inv.spine inv.authority keeps
      logical inv.roots extended.1 sealed
  · exact fun kind => FvapiProof.Store.K2Covered.seal_covered shape inv.covered inv.tails
      inv.valid valid grown extended.1 inv.chunks inv.clean inv.spine inv.authority inv.roots
      keeps logical indexBound sealed kind
  · rw [FvapiProof.Store.K2Sizes.sealBatchChunks_sizes sealed]
    exact FvapiProof.Store.K2Sizes.sizesStored_empty _
  · rw [stateIs, delivery_keeps valid rootsBound (dataGrows_of_grown grownRoot).2]
    exact batchDelivery

/-- The root invariant reads the size cache through its own field alone. -/
theorem rootInv_sizes {r : SealedRoot} {x : IndexSizes} (inv : RootInvBase r)
    (stored : FvapiProof.Store.K2Sizes.SizesStored x r.data) : RootInvBase { r with sizes := x } :=
  ⟨inv.valid, inv.chunks, inv.clean, inv.roots, inv.spine, inv.live, inv.gens, inv.rows,
    inv.tails, ⟨inv.authority.selected, inv.authority.head, inv.authority.items⟩, inv.covered,
    stored, inv.delivery⟩

/-- `batch_seal_inv` for the shipped (sized) seal: the frozen seal's root + the new size cache. -/
theorem batch_seal_inv_sized (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.Sha256Output32) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : PreparedBatch}
    (inv : RootInv before) (stagedGrows : DataGrows before.data staged)
    (ran : decideBatchPreparedWith (constructionValidIdx before.gens before.rows before.state)
      implementation sha256 before.state now entropy staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256) =
        .ok batch)
    (sealed : sealBatchChunksSized before.state.founder limits before batch.state batch.data
      clock = .ok root) :
    RootInvBase root ∧ DataGrows before.data root.data ∧ root.state.founder = before.state.founder ∧
      ∀ kind, (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
        (root.layout.views.get kind).tailBytes ≤ limits.tailBytes := by
  rw [FvapiProof.Store.K2Sizes.sealBatchChunksSized_eq
    (fun k => FvapiProof.Store.K2Sizes.partSize_extend inv.clean inv.sizes k)] at sealed
  obtain ⟨frozenRoot, frozen, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sealed
  obtain ⟨frozenInv, grows, founderIs, caps⟩ :=
    batch_seal_inv implementation policy bridge shape inv stagedGrows ran frozen
  exact ⟨rootInv_sizes frozenInv
    (FvapiProof.Store.K2Sizes.sizesStored_after inv.sizes grows.1 frozenInv.clean), grows,
    founderIs, caps⟩

/-- `demand_seal_inv` for the shipped (sized) seal. -/
theorem demand_seal_inv_sized (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.Sha256Output32) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {ids tape rest : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : DemandBatch}
    (inv : RootInv before) (stagedGrows : DataGrows before.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx before.gens before.rows
      before.state) implementation sha256 before.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256)).run
        tape = (.ok batch, rest))
    (sealed : sealBatchChunksSized before.state.founder limits before batch.state batch.data
      clock = .ok root) :
    RootInvBase root ∧ DataGrows before.data root.data ∧ root.state.founder = before.state.founder ∧
      ∀ kind, (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
        (root.layout.views.get kind).tailBytes ≤ limits.tailBytes := by
  rw [FvapiProof.Store.K2Sizes.sealBatchChunksSized_eq
    (fun k => FvapiProof.Store.K2Sizes.partSize_extend inv.clean inv.sizes k)] at sealed
  obtain ⟨frozenRoot, frozen, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sealed
  obtain ⟨frozenInv, grows, founderIs, caps⟩ :=
    demand_seal_inv implementation policy bridge shape inv stagedGrows hids htape ran frozen
  exact ⟨rootInv_sizes frozenInv
    (FvapiProof.Store.K2Sizes.sizesStored_after inv.sizes grows.1 frozenInv.clean), grows,
    founderIs, caps⟩

/-- The base invariant reads the writer-only sidecars through no field: sidecars exact for the
root's state complete it. -/
theorem rootInv_writer {r : SealedRoot} {p : PositionIndex} {q : PointSidecars}
    {x : BasisIndex}
    (inv : RootInvBase r) (run : FvapiProof.Store.FrozenRun.OnRun r)
    (exact : FvapiProof.Store.A3Positions.PositionsExact p r.state)
    (pointsExact : FvapiProof.Store.A2Points.PointsExact q r.state)
    (factsExact : FvapiProof.Store.A7Facts.FactsExact q.facts r.state)
    (basisExact : FvapiProof.Store.A5Basis.BasisExact x r.state) :
    RootInv { r with positions := p, points := q, basisIdx := x } :=
  ⟨⟨inv.valid, inv.chunks, inv.clean, inv.roots, inv.spine, inv.live, inv.gens, inv.rows,
    inv.tails, ⟨inv.authority.selected, inv.authority.head, inv.authority.items⟩, inv.covered,
    inv.sizes, inv.delivery⟩, FvapiProof.Store.FrozenRun.onRun_project run rfl, exact,
    pointsExact, factsExact, basisExact⟩

/-- `batch_seal_inv` for the shipped seal `sealBatchPoints`: the sized seal's root + the batch's
NEW revisions in the position sidecar + its NEW suffixes in the point sidecars. -/
theorem batch_seal_inv_points (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.Sha256Output32) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : PreparedBatch}
    (inv : RootInv before) (stagedGrows : DataGrows before.data staged)
    (ran : decideBatchPreparedWith (constructionValidIdx before.gens before.rows before.state)
      implementation sha256 before.state now entropy staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256) =
        .ok batch)
    (sealed : sealBatchPoints before.state.founder limits before batch.state batch.data clock =
      .ok root) :
    RootInv root ∧ DataGrows before.data root.data ∧ root.state.founder = before.state.founder ∧
      (∀ kind, (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
        (root.layout.views.get kind).tailBytes ≤ limits.tailBytes) ∧
      FvapiProof.Store.FrozenRun.Published before root := by
  obtain ⟨-, -, keeps, -, -, -⟩ := driverBatch_premises implementation policy bridge inv.gens
    inv.rows inv.valid inv.roots stagedGrows ran
  obtain ⟨onRun, published⟩ := FvapiProof.Store.FrozenRun.publication_points shape
    (founder_token inv.valid) inv.live inv.spine keeps
    (fun k => FvapiProof.Store.K2Sizes.partSize_extend inv.clean inv.sizes k) inv.run sealed
  obtain ⟨a3, a3Ran, rfl⟩ := FvapiProof.Store.A2Points.sealBatchPoints_ok sealed
  obtain ⟨sized, sizedRan, rfl⟩ := FvapiProof.Store.A3Seal.sealBatchA3_ok a3Ran
  obtain ⟨baseInv, grows, founderIs, caps⟩ :=
    batch_seal_inv_sized implementation policy bridge shape inv stagedGrows ran sizedRan
  have stateIs : sized.state = batch.state := by
    rw [FvapiProof.Store.K2Sizes.sealBatchChunksSized_eq
      (fun k => FvapiProof.Store.K2Sizes.partSize_extend inv.clean inv.sizes k)] at sizedRan
    obtain ⟨frozenRoot, frozen, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sizedRan
    exact (sealBatchChunks_root frozen).1
  have appends := batch_appends inv.gens inv.rows ran
  refine ⟨rootInv_writer (r := sized) baseInv
    (FvapiProof.Store.FrozenRun.onRun_project onRun rfl) ?_ ?_ ?_ ?_, grows, founderIs, caps,
    published⟩
  · rw [stateIs]
    exact FvapiProof.Store.A3Positions.positionsExact_extend inv.positions appends.revisions
  · rw [stateIs]
    exact FvapiProof.Store.A2Points.pointsExact_extend inv.points appends.origins appends.answers
      appends.entries appends.deliveries
  · have valid : (toState batch.state).Valid := by
      rw [← stateIs]
      exact baseInv.valid
    rw [stateIs]
    exact FvapiProof.Store.A7Facts.factsExact_extend inv.facts appends.revisions valid
  · rw [stateIs]
    exact FvapiProof.Store.A5Basis.basisExact_seal inv.basis (batch_sealShape inv.gens inv.rows ran)

/-- `demand_seal_inv` for the shipped seal `sealBatchPoints`. -/
theorem demand_seal_inv_points (implementation : Fvapi.Store.OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    (shape : FvapiSpec.Store.Formats.Sha256Output32) {ρ ε : Type}
    {before root : SealedRoot} {staged : CandidateData} {now clock : Nat}
    {ids tape rest : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {limits : Limits} {batch : DemandBatch}
    (inv : RootInv before) (stagedGrows : DataGrows before.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx before.gens before.rows
      before.state) implementation sha256 before.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx before.gens before.rows before.state before.state.founder sha256)).run
        tape = (.ok batch, rest))
    (sealed : sealBatchPoints before.state.founder limits before batch.state batch.data clock =
      .ok root) :
    RootInv root ∧ DataGrows before.data root.data ∧ root.state.founder = before.state.founder ∧
      (∀ kind, (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
        (root.layout.views.get kind).tailBytes ≤ limits.tailBytes) ∧
      FvapiProof.Store.FrozenRun.Published before root := by
  obtain ⟨-, -, keeps, -, -, -⟩ := demandBatch_premises implementation policy bridge inv.gens
    inv.rows inv.valid inv.roots stagedGrows hids htape ran
  obtain ⟨onRun, published⟩ := FvapiProof.Store.FrozenRun.publication_points shape
    (founder_token inv.valid) inv.live inv.spine keeps
    (fun k => FvapiProof.Store.K2Sizes.partSize_extend inv.clean inv.sizes k) inv.run sealed
  obtain ⟨a3, a3Ran, rfl⟩ := FvapiProof.Store.A2Points.sealBatchPoints_ok sealed
  obtain ⟨sized, sizedRan, rfl⟩ := FvapiProof.Store.A3Seal.sealBatchA3_ok a3Ran
  obtain ⟨baseInv, grows, founderIs, caps⟩ :=
    demand_seal_inv_sized implementation policy bridge shape inv stagedGrows hids htape ran
      sizedRan
  have stateIs : sized.state = batch.state := by
    rw [FvapiProof.Store.K2Sizes.sealBatchChunksSized_eq
      (fun k => FvapiProof.Store.K2Sizes.partSize_extend inv.clean inv.sizes k)] at sizedRan
    obtain ⟨frozenRoot, frozen, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sizedRan
    exact (sealBatchChunks_root frozen).1
  have appends := demand_appends inv.gens inv.rows hids htape ran
  refine ⟨rootInv_writer (r := sized) baseInv
    (FvapiProof.Store.FrozenRun.onRun_project onRun rfl) ?_ ?_ ?_ ?_, grows, founderIs, caps,
    published⟩
  · rw [stateIs]
    exact FvapiProof.Store.A3Positions.positionsExact_extend inv.positions appends.revisions
  · rw [stateIs]
    exact FvapiProof.Store.A2Points.pointsExact_extend inv.points appends.origins appends.answers
      appends.entries appends.deliveries
  · have valid : (toState batch.state).Valid := by
      rw [← stateIs]
      exact baseInv.valid
    rw [stateIs]
    exact FvapiProof.Store.A7Facts.factsExact_extend inv.facts appends.revisions valid
  · rw [stateIs]
    exact FvapiProof.Store.A5Basis.basisExact_seal inv.basis
      (demand_sealShape inv.gens inv.rows hids htape ran)

/-- G4 genesis: the live genesis root (store id 32 hex, token founder) satisfies the invariant. -/
theorem genesis_inv {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder sha256 store now = .ok root)
    (storeValid : FvapiSpec.Store.Hex 32 store)
    (founderValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) : RootInv root := by
  have stateEq := FvapiProof.Store.N6Seal.finishLive_state sealed
  have founderIs : root.state.founder = founder := by rw [stateEq]
  obtain ⟨gens, rows⟩ := FvapiProof.Store.N6Seal.sealGenesisLive_exact sealed
  obtain ⟨-, layoutIs, -⟩ := finishLive_spec sealed
  refine ⟨⟨?_, sealGenesisLive_chunks sealed, ?_, ?_, sealGenesisLive_inv sealed,
    exact_genesis sealed, gens, rows, ?_, FvapiProof.Store.F2Seal.genesis_authority sealed,
    fun kind => FvapiProof.Store.K2Covered.genesis_covered sealed kind,
    (by rw [FvapiProof.Store.K2Sizes.sealGenesisLive_sizes sealed]
        exact FvapiProof.Store.K2Sizes.sizesStored_empty _), ?_⟩,
    FvapiProof.Store.FrozenRun.genesis_onRun sealed,
    FvapiProof.Store.A3Seal.genesis_positions sealed,
    FvapiProof.Store.A2Points.genesis_points sealed, FvapiProof.Store.A7Facts.genesis_facts sealed,
    FvapiProof.Store.A5Basis.genesis_basis sealed⟩
  · rw [stateEq]
    exact FvapiProof.Store.Model.Authority.genesisValid store founder storeValid founderValid
  · rw [founderIs]
    exact sealGenesisLive_clean sealed sha256
  · intro l member
    rw [stateEq] at member
    simp [FvapiProof.Store.Hist.flatMap_eq] at member
  · intro kind
    rw [layoutIs, stateEq]
    cases kind <;> exact ⟨Nat.zero_le _, rfl, rfl⟩
  · rw [stateEq]
    rfl

/-- SW-K7: a reconstructed (opened) root passed startup's full delivery check over its own
bindings (both routes reach `reconstruct`). -/
theorem reconstruct_delivery {hash : Hash} {limits : Limits}
    {current generation : Fvapi.Json.Value} {root : AnyRecordRef} {cache : ReadCache}
    {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache
      selected = .ok sealed) :
    deliveryEventsExact sealed.state sealed.data.address = true := by
  open FvapiProof.Store.StartupSound in
  unfold Fvapi.Store.Startup.reconstruct at accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨values, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨initial, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨⟨working, data⟩, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨delivery, accepted⟩ := guard_ok accepted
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
  exact Classical.not_not.mp delivery

/-- G4 startup (both routes: the resumable route reaches `startup`'s result): a successfully
opened root with a valid state satisfies the invariant (its roots bound via startup's own meaning
check over every authority root). -/
theorem startup_inv {limits : Limits} {current : Bytes} {objects : ObjectObservations}
    {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup sha256 limits current objects = (.ok sealed, reads))
    (valid : (toState sealed.state).Valid) : RootInv sealed := by
  obtain ⟨gens, rows⟩ := FvapiProof.Store.N6Seal.startup_sidecars opened
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  obtain ⟨meanings, -⟩ := FvapiProof.Store.K2CleanStartup.reconstruct_guards recon
  refine ⟨⟨valid, FvapiProof.Store.K2Startup.startup_chunks opened valid,
    FvapiProof.Store.K2CleanStartup.startup_clean opened valid, ?_, startup_spineInv opened,
    FvapiProof.Store.LiveStartup.exact_startup opened, gens, rows, startup_tails opened,
    FvapiProof.Store.F2Startup.startup_authority opened,
    fun kind => FvapiProof.Store.K2Covered.startup_covered opened kind,
    (by rw [FvapiProof.Store.K2Sizes.startup_sizes opened]
        exact FvapiProof.Store.K2Sizes.sizesStored_empty _), reconstruct_delivery recon⟩,
    FvapiProof.Store.FrozenRun.startup_onRun opened,
    FvapiProof.Store.A3Seal.startup_positions opened,
    FvapiProof.Store.A2Points.startup_points opened, FvapiProof.Store.A7Facts.startup_facts opened,
    FvapiProof.Store.A5Basis.startup_basis opened⟩
  intro l member
  exact FvapiProof.Store.K2CleanStartup.bound_of_kind
    (meaning_bound valid (List.all_eq_true.mp meanings l member))

end Step

#print axioms driverBatch_premises
#print axioms batch_seal_inv
#print axioms genesis_inv
#print axioms startup_inv
#print axioms demandBatch_premises
#print axioms demand_seal_inv

end FvapiProof.Store.G4Step
