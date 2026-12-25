import FvapiProof.Store.LivePin
import Fvapi.Store.ModelWriter

open private Fvapi.Store.ModelWriter.calls Fvapi.Store.ModelWriter.namespaceDirectories
  Fvapi.Store.ModelWriter.dependencies Fvapi.Store.ModelWriter.generation
  Fvapi.Store.ModelWriter.current Fvapi.Store.ModelWriter.start from Fvapi.Store.ModelWriter

/-! Store walks SW-K1 publication: the model writer's programs (d5e6fa2) restated with each root's
`selected` explicit. On a legal adjacent pair (the shipped live seal of an exact previous root)
and at genesis, the shipped `publication` + `initialization` = the frozen programs of the frozen
seal's roots, instruction for instruction: object files (bytes + order), barriers, the no-effect
branch, ticket + unkeyed completions, initial-only syncs. -/
namespace FvapiProof.Store.LiveWriter

open Fvapi.Store Fvapi.Store.ModelIO FvapiProof.Store.LiveUse FvapiProof.Store.LivePin
  FvapiProof.Store.LiveSeal FvapiProof.Store.LiveExact

/-- d5e6fa2 `dependencies`, the root's `selected` = `selected`. -/
def dependenciesFrozen (mode : NamespaceMode) (root : SealedRoot)
    (selected inherited : List ObjectKey) (initial : Bool := false) : List Instruction :=
  let base : Std.HashSet ObjectKey := inherited.foldl (·.insert ·) {}
  let generationKey := objectKey (.record root.reference)
  let needed := selected.filter fun key => !base.contains key && key != generationKey
  let objects := root.data.cacheFor needed
  (objects.map fun item => .file ⟨objectPath item.key, item.bytes, "object_temp", mode,
    .immutable []⟩) ++
    Fvapi.Store.ModelWriter.calls [.syncDirectory "records" "records",
      .syncDirectory "blobs" "blobs"] ++
    if initial then Fvapi.Store.ModelWriter.calls [.syncDirectory "$root" "root"] else []

/-- d5e6fa2 `publication`, the two roots' `selected` lists explicit. -/
def publicationFrozen (machine : Machine) (mode : NamespaceMode) (before after : SealedRoot)
    (beforeSelected afterSelected : List ObjectKey) (tickets : List String)
    (unkeyed : List Nat := []) : Machine :=
  let publication := if before.state.counters.operation = after.state.counters.operation then []
    else dependenciesFrozen mode after afterSelected beforeSelected ++
      [.phase "dependencies.durable"] ++ Fvapi.Store.ModelWriter.generation mode after ++
      [Fvapi.Store.ModelWriter.current mode after false]
  let completed := tickets.flatMap fun ticket =>
    [.completion ticket after.state.generation, .phase "completion.released"]
  Fvapi.Store.ModelWriter.start machine (.phase "batch.staged" :: publication ++ completed ++
    unkeyed.map Instruction.unkeyedCompletion)

/-- d5e6fa2 `initialization`, the root's `selected` explicit. -/
def initializationFrozen (machine : Machine) (mode : NamespaceMode) (root : SealedRoot)
    (selected : List ObjectKey) : Machine :=
  let program := Fvapi.Store.ModelWriter.calls [.openDirectory "$parent" "parent" "root_parent",
      .stat "parent" .directory, .mkdir "$root" "root" true] ++
    [.phase "init.root_created"] ++ Fvapi.Store.ModelWriter.calls [.openDirectory "$root" "root"
      "root", .stat "root" .directory, .create "LOCK" "lock" "lock", .stat "lock" .regular,
      .syncFile "lock", .lock] ++ [.phase "init.locked"] ++
    Fvapi.Store.ModelWriter.calls [.mkdir "records" "records" false,
      .mkdir "blobs" "blobs" false, .mkdir "tmp" "tmp" false] ++
    Fvapi.Store.ModelWriter.namespaceDirectories ++ dependenciesFrozen mode root selected [] true ++
    Fvapi.Store.ModelWriter.calls [.syncDirectory "$parent" "root_parent"] ++
    [.phase "init.dependencies_durable"] ++
    Fvapi.Store.ModelWriter.generation mode root ++ [Fvapi.Store.ModelWriter.current mode root true]
  Fvapi.Store.ModelWriter.start machine program

/-! ### Program equality over the refinement's `fresh` -/

theorem dependencies_frozen (mode : NamespaceMode) (root : SealedRoot)
    {beforeReads afterReads : List ObjectKey} {live : LiveSet}
    (refined : root.fresh = afterReads.filter fun key => !live.contains key)
    (same : ∀ key, live.contains key = true ↔ key ∈ beforeReads) (initial : Bool) :
    Fvapi.Store.ModelWriter.dependencies mode root initial =
      dependenciesFrozen mode root afterReads beforeReads initial := by
  unfold Fvapi.Store.ModelWriter.dependencies dependenciesFrozen
  simp only [needed_live refined same]

theorem publication_frozen (machine : Machine) (mode : NamespaceMode) (before after : SealedRoot)
    {beforeReads afterReads : List ObjectKey} (tickets : List String) (unkeyed : List Nat)
    (refined : after.fresh = afterReads.filter fun key => !before.live.contains key)
    (same : ∀ key, before.live.contains key = true ↔ key ∈ beforeReads) :
    Fvapi.Store.ModelWriter.publication machine mode before after tickets unkeyed =
      publicationFrozen machine mode before after beforeReads afterReads tickets unkeyed := by
  unfold Fvapi.Store.ModelWriter.publication publicationFrozen
  rw [dependencies_frozen mode after refined same false]

/-- No effect (equal operation counters: the driver's unsealed `.ok root` branch, before = after):
both programs take the `[]` arm ⇒ equal for any selected lists. -/
theorem publication_noEffect (machine : Machine) (mode : NamespaceMode) (before after : SealedRoot)
    (beforeSelected afterSelected : List ObjectKey) (tickets : List String) (unkeyed : List Nat)
    (same : before.state.counters.operation = after.state.counters.operation) :
    Fvapi.Store.ModelWriter.publication machine mode before after tickets unkeyed =
      publicationFrozen machine mode before after beforeSelected afterSelected tickets unkeyed := by
  unfold Fvapi.Store.ModelWriter.publication publicationFrozen
  simp [same]

theorem same_empty (key : ObjectKey) :
    ({} : LiveSet).contains key = true ↔ key ∈ ([] : List ObjectKey) := by
  simp [LiveSet.contains]

theorem initialization_frozen (machine : Machine) (mode : NamespaceMode) (root : SealedRoot)
    {reads : List ObjectKey}
    (refined : root.fresh = reads.filter fun key => !({} : LiveSet).contains key) :
    Fvapi.Store.ModelWriter.initialization machine mode root =
      initializationFrozen machine mode root reads := by
  unfold Fvapi.Store.ModelWriter.initialization initializationFrozen
  rw [dependencies_frozen mode root refined same_empty true]

/-! ### The frozen programs read a root only through its projection -/

theorem eta_project {first second : SealedRoot} (same : project first = project second) :
    second = { first with
      frozenSelected := second.frozenSelected
      live := second.live
      fresh := second.fresh
      gens := second.gens
      rows := second.rows
      written := second.written
      chunks := second.chunks
      sizes := second.sizes
      positions := second.positions
      points := second.points
      basisIdx := second.basisIdx } := by
  cases first
  cases second
  simp only [project, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
  rfl

theorem publicationFrozen_project {machine : Machine} {mode : NamespaceMode}
    {before first second : SealedRoot} {beforeSelected afterSelected : List ObjectKey}
    {tickets : List String} {unkeyed : List Nat} (same : project first = project second) :
    publicationFrozen machine mode before first beforeSelected afterSelected tickets unkeyed =
      publicationFrozen machine mode before second beforeSelected afterSelected tickets
        unkeyed := by
  rw [eta_project same]
  rfl

theorem initializationFrozen_project {machine : Machine} {mode : NamespaceMode}
    {first second : SealedRoot} {selected : List ObjectKey}
    (same : project first = project second) :
    initializationFrozen machine mode first selected =
      initializationFrozen machine mode second selected := by
  rw [eta_project same]
  rfl

/-! ### The shipped seal's programs = the frozen seal's -/

theorem frozenReads_project {hash : Hash} {first second : SealedRoot}
    (same : project first = project second) : frozenReads hash first = frozenReads hash second := by
  rw [eta_project same]
  rfl

/-- The batch publication: the shipped live seal of an exact previous root (`Keeps` = the seal
premise, owed by the driver) emits the frozen program of the frozen seal of the same inputs; the
frozen seal's `selected` = the shipped root's `frozenReads`. `frozenReads hash before` = the frozen
run's `before.selected` holds one step at a time (`frozenReads_project` + `sealBatch_selected` /
`startup_selected`); over a whole run it needs the driver simulation (review row SW-K1 G4). -/
theorem publication_live {founder : String} {hash : Hash} {limits : Limits}
    {before after : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (exact : LiveExact hash before.data.observe before.live before.reference)
    (keeps : Keeps before.data candidate)
    (sealed : sealBatchLive founder hash limits before state candidate now = .ok after)
    (machine : Machine) (mode : NamespaceMode) (tickets : List String) (unkeyed : List Nat) :
    ∃ frozen, sealBatch founder hash limits before state candidate now = .ok frozen ∧
      project after = project frozen ∧ frozen.frozenSelected = frozenReads hash after ∧
      Fvapi.Store.ModelWriter.publication machine mode before after tickets unkeyed =
        publicationFrozen machine mode before frozen (frozenReads hash before)
          frozen.frozenSelected tickets unkeyed := by
  obtain ⟨rank, sound⟩ := exact_sound exact
  have refines := sealBatchLive_refines (founder := founder) (hash := hash) (limits := limits)
    (before := before) (state := state) (candidate := candidate) (now := now)
    (sound_keeps sound keeps)
  rw [sealed] at refines
  cases frozenAt : sealBatch founder hash limits before state candidate now with
  | error failure =>
    rw [frozenAt] at refines
    cases refines
  | ok frozen =>
    rw [frozenAt] at refines
    obtain ⟨projected, refined⟩ := refines
    obtain ⟨keys, E, sameKeys, -, -⟩ := exact_reads exact
    have same : ∀ key, before.live.contains key = true ↔ key ∈ frozenReads hash before :=
      fun key => FvapiProof.Store.LiveWalk.contains_iff.trans ((E.support key).trans (sameKeys key))
    refine ⟨frozen, rfl, projected, ?_, ?_⟩
    · exact (sealBatch_selected frozenAt).trans (frozenReads_project projected.symm)
    · rw [publication_frozen machine mode before after tickets unkeyed refined same]
      exact publicationFrozen_project projected

/-- Genesis initialization: the shipped genesis seal emits the frozen initialization program. -/
theorem initialization_live {founder : String} {hash : Hash} {store : String} {now : Nat}
    {root : SealedRoot} (sealed : sealGenesisLive founder hash store now = .ok root)
    (machine : Machine) (mode : NamespaceMode) :
    ∃ frozen, sealGenesis founder hash store now = .ok frozen ∧ project root = project frozen ∧
      frozen.frozenSelected = frozenReads hash root ∧
      Fvapi.Store.ModelWriter.initialization machine mode root =
        initializationFrozen machine mode frozen frozen.frozenSelected := by
  have refines := sealGenesisLive_refines founder hash store now
  rw [sealed] at refines
  cases frozenAt : sealGenesis founder hash store now with
  | error failure =>
    rw [frozenAt] at refines
    cases refines
  | ok frozen =>
    rw [frozenAt] at refines
    obtain ⟨projected, refined⟩ := refines
    refine ⟨frozen, rfl, projected, ?_, ?_⟩
    · exact (sealGenesis_selected frozenAt).trans (frozenReads_project projected.symm)
    · rw [initialization_frozen machine mode root refined]
      exact initializationFrozen_project projected

end FvapiProof.Store.LiveWriter
