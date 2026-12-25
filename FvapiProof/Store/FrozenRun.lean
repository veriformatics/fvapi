import FvapiProof.Store.LiveWriter
import FvapiProof.Store.LiveStartup
import FvapiProof.Store.K2Sizes
import FvapiProof.Store.A2Points
import FvapiProof.Store.A3Seal

open private Fvapi.Store.finish Fvapi.Store.finishLive from Fvapi.Store.Seal

/-! Store walks SW-K1 for the shipped seal `sealBatchPoints`, over a whole run. The frozen writer
kept each root's full closure list (`selected`, d5e6fa2) beside it: genesis + every seal stored the
list of their closing walk (`finish`), startup the list of its own visit. `RunRoot root kept` =
`root`, up to the writer-only fields (`project`), is a root of such a run and `kept` the list stored
with it; `runRoot_reads`: that list = `frozenReads` of the shipped root, at every root of the run.
The closing walk is taken over the data + layout the shipped seal wrote (the checkpoint's chunk
split is the shipped one: format v2). `publication_points`: the shipped publication = the frozen
program over the two lists the run stored. -/
namespace FvapiProof.Store.FrozenRun

open Fvapi.Store FvapiProof.Store.LiveUse FvapiProof.Store.LivePin FvapiProof.Store.LiveSeal
open FvapiProof.Store.LiveExact FvapiProof.Store.LiveWriter FvapiProof.Store.N4Spine

inductive RunRoot : SealedRoot → List ObjectKey → Prop
  | genesis {founder store : String} {now : Nat} {root frozen : SealedRoot} :
      sealGenesis founder sha256 store now = .ok frozen → project root = project frozen →
      RunRoot root frozen.frozenSelected
  | sealed {founder : String} {state : State} {data : CandidateData} {layout : RootLayout}
      {now : Nat} {before root frozen : SealedRoot} {kept : List ObjectKey} :
      RunRoot before kept → Keeps before.data data →
      Fvapi.Store.finish founder sha256 state data layout (some before.reference) now = .ok frozen →
      project root = project frozen → RunRoot root frozen.frozenSelected
  | opened {limits : Limits} {current : Bytes} {objects : ObjectObservations}
      {reads : List ObjectKey} {root frozen : SealedRoot} :
      startup sha256 limits current objects = (.ok frozen, reads) → project root = project frozen →
      RunRoot root frozen.frozenSelected

/-- The list a run stored with a root = the shipped root's own closure reads. -/
theorem runRoot_reads {root : SealedRoot} {kept : List ObjectKey} (run : RunRoot root kept) :
    kept = frozenReads sha256 root := by
  cases run with
  | genesis sealed same =>
    exact (sealGenesis_selected sealed).trans (frozenReads_project same.symm)
  | sealed _ _ finished same =>
    exact (finish_selected finished).trans (frozenReads_project same.symm)
  | opened started same =>
    exact (FvapiProof.Store.LiveStartup.startup_selected started).trans
      (frozenReads_project same.symm)

theorem runRoot_project {first second : SealedRoot} {kept : List ObjectKey}
    (run : RunRoot first kept) (same : project second = project first) : RunRoot second kept := by
  cases run with
  | genesis sealed at' => exact .genesis sealed (same.trans at')
  | sealed before grown finished at' => exact .sealed before grown finished (same.trans at')
  | opened started at' => exact .opened started (same.trans at')

/-- A root of a run, its stored list named by the shipped root. -/
def OnRun (root : SealedRoot) : Prop := RunRoot root (frozenReads sha256 root)

theorem onRun_of {root : SealedRoot} {kept : List ObjectKey} (run : RunRoot root kept) :
    OnRun root := by
  have reads := runRoot_reads run
  subst reads
  exact run

theorem onRun_project {first second : SealedRoot} (run : OnRun first)
    (same : project second = project first) : OnRun second :=
  onRun_of (runRoot_project run same)

theorem genesis_onRun {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder sha256 store now = .ok root) : OnRun root := by
  have refines := sealGenesisLive_refines founder sha256 store now
  rw [sealed] at refines
  cases frozenAt : sealGenesis founder sha256 store now with
  | error failure =>
    rw [frozenAt] at refines
    cases refines
  | ok frozen =>
    rw [frozenAt] at refines
    exact onRun_of (.genesis frozenAt refines.1)

theorem startup_onRun {limits : Limits} {current : Bytes} {objects : ObjectObservations}
    {root : SealedRoot} {reads : List ObjectKey}
    (opened : startup sha256 limits current objects = (.ok root, reads)) : OnRun root :=
  onRun_of (.opened opened rfl)

/-- The shipped publication of a pair of roots = the frozen program over the two lists a run stores
with them, for every machine, mode + completion list. -/
def Published (before after : SealedRoot) : Prop :=
  ∀ (machine : ModelIO.Machine) (mode : NamespaceMode) (tickets : List String)
    (unkeyed : List Nat),
    ModelWriter.publication machine mode before after tickets unkeyed =
      publicationFrozen machine mode before after (frozenReads sha256 before)
        (frozenReads sha256 after) tickets unkeyed

/-- A batch without effects keeps its root: no publication part, on either side. -/
theorem published_same (root : SealedRoot) : Published root root :=
  fun machine mode tickets unkeyed =>
    publication_noEffect machine mode root root _ _ tickets unkeyed rfl

/-- The chunk seal's closing walk against the frozen `finish` over the same data + layout: it
succeeds with the shipped root's projection, and the shipped `fresh` = its list outside the previous
live set, in order. -/
theorem chunks_finish (shape : FvapiSpec.Store.Formats.Sha256Output32) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (exact : LiveExact sha256 before.data.observe before.live before.reference)
    (inv : SpineInv before) (keeps : Keeps before.data candidate)
    (sealed : sealBatchChunks founder limits before state candidate now = .ok root) :
    ∃ data frozen, Keeps before.data data ∧
      Fvapi.Store.finish founder sha256 state data root.layout (some before.reference) now =
        .ok frozen ∧ project root = project frozen ∧
      root.fresh = frozen.frozenSelected.filter fun key => !before.live.contains key := by
  obtain ⟨⟨validA, validR, validAn, validC⟩, storedA, storedR, storedAn, storedC⟩ := inv
  unfold sealBatchChunks at sealed
  dsimp only at sealed
  obtain ⟨⟨d1, h1, w1⟩, r1, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c1 := certified_stored (founder := founder) storedA keeps
  have k1 := appendItemsSpine_keeps shape callerValid validA c1 r1
  dsimp only at sealed
  obtain ⟨⟨d2, h2, w2⟩, r2, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c2 := certified_stored (founder := founder) storedR (keeps_trans keeps k1)
  have k12 := appendItemsSpine_keeps shape callerValid validR c2 r2
  dsimp only at sealed
  obtain ⟨⟨d3, h3, w3⟩, r3, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c3 := certified_stored (founder := founder) storedAn
    (keeps_trans keeps (keeps_trans k1 k12))
  have k23 := appendItemsSpine_keeps shape callerValid validAn c3 r3
  dsimp only at sealed
  obtain ⟨⟨d4, h4, w4⟩, r4, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have c4 := certified_stored (founder := founder) storedC
    (keeps_trans keeps (keeps_trans k1 (keeps_trans k12 k23)))
  have k34 := appendItemsSpine_keeps shape callerValid validC c4 r4
  dsimp only at sealed
  obtain ⟨⟨d5, views, side⟩, r5, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have grown : Keeps before.data d5 := keeps_trans keeps (keeps_trans k1 (keeps_trans k12
    (keeps_trans k23 (keeps_trans k34 (FvapiProof.Store.K2Seal.refreshViewsChunks_keeps r5)))))
  dsimp only at sealed
  obtain ⟨sealedRoot, r6, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  obtain ⟨-, layoutIs, -⟩ := finishLive_spec r6
  obtain ⟨rank, sound⟩ := exact_sound exact
  have refines := finishLive_refines (founder := founder) (hash := sha256) (state := state)
    (data := d5) (layout := ⟨h1, h2, h3, h4, views⟩)
    (before := some (before.reference, before.live)) (now := now) (sound_keeps sound grown)
  rw [r6] at refines
  dsimp only [Option.map_some, Option.getD_some] at refines
  cases frozenAt : Fvapi.Store.finish founder sha256 state d5 ⟨h1, h2, h3, h4, views⟩
      (some before.reference) now with
  | error failure =>
    rw [frozenAt] at refines
    cases refines
  | ok frozen =>
    rw [frozenAt] at refines
    refine ⟨d5, frozen, grown, ?_, refines.1, refines.2⟩
    dsimp only
    rw [layoutIs]
    exact frozenAt

/-- `chunks_finish` for the shipped seal. -/
theorem points_finish (shape : FvapiSpec.Store.Formats.Sha256Output32) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (exact : LiveExact sha256 before.data.observe before.live before.reference)
    (inv : SpineInv before) (keeps : Keeps before.data candidate)
    (counts : ∀ kind, ∀ e ∈ ((before.chunks.extend before.state state).get kind).parts.toList,
      partSize (before.sizes.get kind) e.2 = e.2.items.length)
    (sealed : sealBatchPoints founder limits before state candidate now = .ok root) :
    ∃ data frozen, Keeps before.data data ∧
      Fvapi.Store.finish founder sha256 state data root.layout (some before.reference) now =
        .ok frozen ∧ project root = project frozen ∧
      root.fresh = frozen.frozenSelected.filter fun key => !before.live.contains key := by
  obtain ⟨a3, a3Ran, rfl⟩ := FvapiProof.Store.A2Points.sealBatchPoints_ok sealed
  obtain ⟨sized, sizedRan, rfl⟩ := FvapiProof.Store.A3Seal.sealBatchA3_ok a3Ran
  rw [FvapiProof.Store.K2Sizes.sealBatchChunksSized_eq counts] at sizedRan
  obtain ⟨chunked, ran, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok sizedRan
  obtain ⟨data, frozen, held⟩ := chunks_finish shape callerValid exact inv keeps ran
  exact ⟨data, frozen, held⟩

/-- One step of the run at the shipped seal: the installed root is on the run, and the pair is
`Published`. -/
theorem publication_points (shape : FvapiSpec.Store.Formats.Sha256Output32) {founder : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str founder)) {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (exact : LiveExact sha256 before.data.observe before.live before.reference)
    (inv : SpineInv before) (keeps : Keeps before.data candidate)
    (counts : ∀ kind, ∀ e ∈ ((before.chunks.extend before.state state).get kind).parts.toList,
      partSize (before.sizes.get kind) e.2 = e.2.items.length)
    (run : OnRun before)
    (sealed : sealBatchPoints founder limits before state candidate now = .ok root) :
    OnRun root ∧ Published before root := by
  obtain ⟨data, frozen, grown, finished, projected, refined⟩ :=
    points_finish shape callerValid exact inv keeps counts sealed
  have next : RunRoot root frozen.frozenSelected := .sealed run grown finished projected
  refine ⟨onRun_of next, fun machine mode tickets unkeyed => ?_⟩
  obtain ⟨keys, E, sameKeys, -, -⟩ := exact_reads exact
  have same : ∀ key, before.live.contains key = true ↔ key ∈ frozenReads sha256 before :=
    fun key => FvapiProof.Store.LiveWalk.contains_iff.trans ((E.support key).trans (sameKeys key))
  rw [runRoot_reads next] at refined
  exact publication_frozen machine mode before root tickets unkeyed refined same

#print axioms publication_points
#print axioms genesis_onRun
#print axioms startup_onRun

end FvapiProof.Store.FrozenRun
