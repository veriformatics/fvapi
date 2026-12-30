import FvapiProof.Store.G4ModelDriver

open private Fvapi.Store.DevRuntime.importFixture Fvapi.Store.DevRuntime.success
  Fvapi.Store.DevRuntime.failure Fvapi.Store.DevRuntime.invalid from Fvapi.Store.DevRuntime
open private Fvapi.Store.DevRuntime.ModelOps.ok Fvapi.Store.DevRuntime.ModelOps.error
  Fvapi.Store.DevRuntime.ModelOps.invalid from Fvapi.Store.DevModel

/-! Store walks SW-N22, the consumers of the runtime identity invariant (reviewer-34 S2 + S7): every
model machine the session loop holds has the frozen uniqueness facts on its projection
(`modelReached_unique`); witnesses pin the predicate both ways (a raw duplicate is represented
exactly but is not `Singletons`; fresh is; re-creating an inode keeps the frozen refusal). -/
namespace FvapiProof.Store.N22Reached

open Fvapi.Store Fvapi.Store.ModelTables FvapiProof.Store.G4Model FvapiProof.Store.G4ModelDriver
open FvapiProof.Store.N22Unique FvapiProof.Store.G4Driver
open FvapiProof.Store.N22Exact.Core (VersionsOwned project_ofPersistence inode_exact)

/-- G4 end to end, model backend: the held model machine's projection has unique live inode ids,
unique names per live parent and per version, unique window ids, and window-id payloads. -/
theorem modelReached_unique (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {st : DevRuntime.State} {m : ModelIO.Machine} (reached : ModelReached st)
    (held : st.model = some m) :
    UniqueIds m.persistence.project ∧ FileIdsP m.persistence.project := by
  have ok := (modelReached_inv (FvapiProof.Store.History.sha256Shape shape) reached).machine m held
  exact ⟨(singletons_iff m.persistence.wf).mp ok.persistence.single,
    fileIds_iff.mp ok.persistence.fileIds⟩

/-- Two live inodes with id 7, bytes differ, no windows (an owned raw value). -/
def twin : Persistence :=
  ⟨⟨[⟨7, 1, .regular, ⟨#[1]⟩⟩, ⟨7, 1, .regular, ⟨#[2]⟩⟩], []⟩, [], [],
    ⟨false, none, none, false, false⟩, 0, 0, 0⟩

/-- Negative witness: the tables of a raw duplicate keep both entries in order (exact projection)
and answer the first on lookup, yet are not `Singletons`. -/
theorem twin_witness :
    (Core.ofPersistence twin).project = twin ∧ ¬ Singletons (Core.ofPersistence twin) ∧
      (Core.ofPersistence twin).inode 7 = some ⟨7, 1, .regular, ⟨#[1]⟩⟩ := by
  have owned : VersionsOwned twin := by
    intro w inside
    simp [twin] at inside
  have back := project_ofPersistence twin owned
  refine ⟨back, fun single => ?_, ?_⟩
  · have u := (singletons_iff (Core.ofPersistence_wf twin)).mp single
    rw [back] at u
    have dup := u.inodes
    simp [twin] at dup
  · rw [inode_exact (Core.ofPersistence_wf twin), back]
    rfl

/-- Positive witness: the fresh tables are `Singletons`. -/
theorem fresh_singletons : Singletons (Core.ofPersistence ModelIO.freshParent) :=
  fresh_runtime.single

/-- Positive witness: re-creating a live inode keeps the frozen refusal (`.invalid`). -/
theorem create_existing {t : Core} {node : Inode} (present : (t.inode node.id).isSome = true) :
    t.step (.create node) = .error .invalid := by
  unfold Core.step
  simp [present, throw, throwThe, MonadExceptOf.throw]
  rfl

/-- Positive witness, a changed success: from the fresh tables, `createDirectory 1` succeeds and the
result carries `RuntimeInv` (no directory window 1 in the fresh value). -/
theorem mkdir_witness :
    ∃ t', (Core.ofPersistence ModelIO.freshParent).step (.createDirectory 1) = .ok t' ∧
      RuntimeInv t' := by
  have absent : (Core.ofPersistence ModelIO.freshParent).directoryWindow? 1 = none := by
    have e := FvapiProof.Store.N22Exact.Core.directoryWindow_exact
      (Core.ofPersistence_wf ModelIO.freshParent) 1
    rw [project_ofPersistence _ FvapiProof.Store.N22Machine.freshParent_owned] at e
    cases h : (Core.ofPersistence ModelIO.freshParent).directoryWindow? 1 with
    | none => rfl
    | some w =>
      rw [h] at e
      simp [ModelIO.freshParent] at e
  have ran : ∃ t', (Core.ofPersistence ModelIO.freshParent).step (.createDirectory 1) = .ok t' := by
    unfold Core.step
    simp [absent]
    exact ⟨_, rfl⟩
  obtain ⟨t', ht⟩ := ran
  exact ⟨t', ht, step_runtime (Core.ofPersistence_wf _) fresh_runtime ht⟩

theorem ok_decision (op : String) (v : Fvapi.Json.Value) :
    textAt (DevRender.ok op v) "decision" = "ok" := by
  simp [DevRender.ok, textAt, FvapiProof.Store.StartupProject.member_object]

theorem error_decision (op : String) (e : RuntimeError) :
    textAt (DevRender.error op e) "decision" = "error" := by
  simp [DevRender.error, textAt, FvapiProof.Store.StartupProject.member_object]

/-- The crash arm itself: an accepted crash reply (`decision = "ok"`) holds a machine whose
projection is the frozen list install on the projected pre-crash machine, over the image the arm
decoded from that projection (refusals answer `decision = "error"`). -/
theorem crashOperation_model {st : DevRuntime.State} {frame : DevProtocol.Frame}
    {r : DevRuntime.Response} (ran : DevRuntime.ModelOps.crashOperation st frame = .ok r)
    (accepted : textAt r.header "decision" = "ok") :
    ∃ machine image m, st.model = some machine ∧
      DevCrash.decode machine.persistence.project frame.header frame.attachments = .ok image ∧
      r.state.model = some m ∧
      m.map Tables.project = DevCrash.install (machine.map Tables.project) image := by
  unfold DevRuntime.ModelOps.crashOperation at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok (by assumption)).elim
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | (rw [show (Fvapi.Store.DevRuntime.ModelOps.invalid st "crash").header =
              DevRender.error "crash" (.semantic .invalid) from rfl, error_decision] at accepted
            exact absurd accepted (by decide))
         | (have same := FvapiProof.Store.N22Crash.crashPause_image ‹crashPause _ _ _ = .ok _›
            subst same
            exact ⟨_, _, _, ‹_›, ‹DevCrash.decode _ _ _ = .ok _›, rfl,
              FvapiProof.Store.N22Cuts.install_exact _ _⟩))

/-- The import arm itself: an accepted model import reply holds a machine whose tables carry
`RuntimeInv` and project to the decoded persistence (refusals answer `decision = "error"`). -/
theorem importFixture_model {st : DevRuntime.State} {config : DevConfig.Config}
    {frame : DevProtocol.Frame} {r : DevRuntime.Response}
    (ran : Fvapi.Store.DevRuntime.importFixture .model st config frame = .ok r)
    (accepted : textAt r.header "decision" = "ok") :
    ∃ used fx m, DevFixture.decode frame.header frame.attachments used = .ok fx ∧
      r.state.model = some m ∧ m.persistence.project = fx.1 ∧ RuntimeInv m.persistence.core := by
  unfold Fvapi.Store.DevRuntime.importFixture at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok (by assumption)).elim
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | (rw [show (Fvapi.Store.DevRuntime.failure st "import" .exists).header =
              DevRender.error "import" .exists from rfl, error_decision] at accepted
            exact absurd accepted (by decide))
         | (rw [show (Fvapi.Store.DevRuntime.invalid st "import").header =
              DevRender.error "import" (.semantic .invalid) from rfl, error_decision] at accepted
            exact absurd accepted (by decide))
         | (have dec := ‹DevFixture.decode _ _ _ = .ok _›
            exact ⟨_, _, _, dec, rfl, (FvapiProof.Store.N22Fixture.import_runtime dec).2,
              (FvapiProof.Store.N22Fixture.import_runtime dec).1⟩))

end FvapiProof.Store.N22Reached
