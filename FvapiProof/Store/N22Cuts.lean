import FvapiProof.Store.N22Machine
import Fvapi.Store.DevCrash
import FvapiRef.Store.Handoff

/-! Store walks SW-N22, the changed cuts outside the interpreter: the producers (fresh, fixture
import, admitted crash install) build tables whose projection is the frozen value they built
before; the continue guard = `continuePause`'s verdict without projecting the machine. -/
namespace FvapiProof.Store.N22Cuts

open Fvapi.Store Fvapi.Store.ModelTables FvapiProof.Store.N22Machine
open FvapiProof.Store.N22Exact.Core (VersionsOwned project_ofPersistence)

theorem bind_ok {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {p : β}
    (h : (x >>= k) = Except.ok p) : ∃ a, x = Except.ok a ∧ k a = Except.ok p := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Import: every version binding names its window's directory (`fixturePersistence` builds each
window's stable version by `filter (parent == window)` and no pending version). -/
theorem fixture_owned {nodes : List FixtureNode} {used : Nat} {p : Persistence}
    (ran : fixturePersistence nodes used = .ok p) : VersionsOwned p := by
  simp only [fixturePersistence] at ran
  split at ran
  · first
    | cases ran
    | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at ran
  obtain ⟨_, _, ran⟩ := bind_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  intro w inside
  simp only [List.mem_map, List.mem_filter] at inside
  obtain ⟨inode, _, rfl⟩ := inside
  refine ⟨fun b hb => ?_, fun v hv => absurd hv List.not_mem_nil⟩
  simp only [List.mem_filter, beq_iff_eq] at hb
  exact hb.2

/-- The imported tables project to the frozen imported persistence. -/
theorem import_exact {nodes : List FixtureNode} {used : Nat} {p : Persistence}
    (ran : fixturePersistence nodes used = .ok p) : (Tables.ofPersistence p).project = p :=
  project_ofPersistence p (fixture_owned ran)

theorem install_owned (before : ModelIO.MachineOf Persistence) (image : Image) :
    VersionsOwned (DevCrash.install before image).persistence := by
  intro w inside
  simp only [DevCrash.install, List.mem_map, List.mem_filter] at inside
  obtain ⟨inode, _, rfl⟩ := inside
  refine ⟨fun b hb => ?_, fun v hv => absurd hv List.not_mem_nil⟩
  simp only [List.mem_filter, beq_iff_eq] at hb
  exact hb.2

/-- A list machine whose versions name their own directories survives re-keying + projection. -/
theorem map_rekey (X : ModelIO.MachineOf Persistence) (owned : VersionsOwned X.persistence) :
    (X.map Tables.ofPersistence).map Tables.project = X := by
  cases X
  simp only [ModelIO.MachineOf.map]
  rw [show (Tables.ofPersistence _).project = _ from project_ofPersistence _ owned]

/-- The crash as shipped (list install on the projected machine, then re-keyed) projects to the
frozen list install on the projected machine. -/
theorem install_exact (before : ModelIO.Machine) (image : Image) :
    ((DevCrash.install (before.map Tables.project) image).map Tables.ofPersistence).map
      Tables.project = DevCrash.install (before.map Tables.project) image :=
  map_rekey _ (install_owned _ image)

/-- The continue guard: `continuePause` succeeds exactly on the paused stop id (its resume point,
the only use of the frozen persistence, is unused by `continueOperation`). -/
theorem continuePause_ok (paused : PausedMachine) (stopId : Nat) :
    (continuePause paused stopId).toBool = (stopId == paused.stopId) := by
  unfold continuePause
  by_cases h : stopId = paused.stopId
  · simp [h, Except.toBool]
  · simp [h, Except.toBool]

end FvapiProof.Store.N22Cuts
