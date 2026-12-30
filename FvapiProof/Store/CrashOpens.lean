import FvapiProof.Store.CrashDemand
import FvapiProof.Store.CrashSession
import FvapiProof.Store.SessionResident

open private Fvapi.Store.Session.framed from Fvapi.Store.Session
open private Fvapi.Store.DevRuntime.openStore from Fvapi.Store.DevRuntime

/-! U4B, B5: an open, from its first instruction on (contract `docs/contracts/U4B-native.md` § 4,
O2 + O4). `Opened`: what it has in hand at its end; `opens_keeps`: whatever the kernel answers, that
is what it comes to. -/
namespace FvapiProof.Store.CrashOpens

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Store.DevRuntime FvapiSpec.Store.Formats
open FvapiSpec.Store (Acknowledgments AllowedRecoveredState)
open FvapiSpec.StoreNative (Kernel Opens)
open FvapiSpec.StoreModel (toLimits toState)
open FvapiProof.Store.WriterInstalled (Installed ceilings startup_installed)
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashTemp FvapiProof.Store.CrashStands FvapiProof.Store.CrashReplace
  FvapiProof.Store.CrashStill FvapiProof.Store.CrashUnborn FvapiProof.Store.CrashShelf
  FvapiProof.Store.CrashShape FvapiProof.Store.CrashDriver FvapiProof.Store.CrashClosure
  FvapiProof.Store.CrashAdopt FvapiProof.Store.CrashWorld FvapiProof.Store.CrashSession
  FvapiProof.Store.CrashPublish FvapiProof.Store.CrashPath
open FvapiProof.Store.SessionResident (Backed startup_backed)

/-! A process as it starts. -/

/-- Its state: the settings + nothing else. -/
def born (settings : Engine.Settings) (limits : Limits) (wall : Nat) : Native.State :=
  { config := some (Engine.config settings limits wall) }

/-- What an open's run is for: the store opened, with what it finds. -/
def openPending (settings : Engine.Settings) (limits : Limits) (wall : Nat) : Deferred :=
  ⟨saveState (born settings limits wall), DevRender.ok "open" (.object []),
    .obj [("blobs", .arr []), ("op", .str "open")], [], [], none, false⟩

/-- A machine that no run has used. -/
def blank (root : Fvapi.Sys.Files.RootPath) : MachineOf Held :=
  { persistence := { root }, nextInode := 1, eventLimit := 0, byteLimit := 0, windowLimit := 0 }

def openMachine (root : Fvapi.Sys.Files.RootPath) (limits : Limits) : MachineOf Held :=
  let machine := Fvapi.Store.ModelWriter.opening (blank root) limits
  { machine with program := .getInstance :: machine.program }

theorem driven_opens (hash : Hash) (settings : Engine.Settings) (limits : Limits) (wall : Nat) :
    driven hash settings (born settings limits wall) (Fvapi.Store.Session.framed "open" []) =
      @ModelOps.resume Held (Held.world hash) (Engine.host settings) (born settings limits wall)
        (openPending settings limits wall) (openMachine settings.root limits) := by
  rw [driven_open rfl rfl rfl]
  rfl

theorem table_empty {m : MachineOf Held} {k : Kernel} (descriptions : m.descriptions = [])
    (locked : m.locked = none) (buffers : m.readBuffers = []) (held : k.held = [])
    (free : k.locked = none) : Table m k [] where
  same := by rw [descriptions]; rfl
  entry := fun _ h => by cases h
  fresh := fun _ h => by cases h
  once := List.nodup_nil
  held := fun _ h => by cases h
  only := fun _ inside => by rw [held] at inside; cases inside
  files := List.nodup_nil
  lock := .inl ⟨locked, free, fun _ h => by cases h⟩
  lone := fun _ h => by cases h
  sole := by rw [held]; exact List.nodup_nil
  buffers := fun _ h => by rw [buffers] at h; cases h

/-! The store in hand. -/

section Opened

variable (hash : Hash) (limits : Limits) (name : String) (honest : Prop)
  (record : Acknowledgments) (met : Prop) (k0 : Kernel)

/-- What an open has found, its run over: the disk is as it was, the store stands on it. -/
structure Opened (m : MachineOf Held) (k : Kernel) (sealed : SealedRoot) (s : Site) (inode : Nat)
    (t : List Open) (root : Open) (top : Space → Open) : Prop where
  program : m.program = []
  opened : m.openedRoot = some sealed
  installed : Installed hash sealed
  backed : Backed sealed
  sound : s.Sound
  called : s.name = name
  found : s.found = k0.disk.live
  at' : At (fun p => Ground p ∧
    Stands honest s [⟨inode, sealed.current.data.toList, closureOf sealed⟩] p) m k t
  desk : Desk t s root top
  same : k.disk.live = k0.disk.live
  barriers : k.honest = k0.honest
  named : k0.disk.live.binding k0.disk.parent name = some s.root.id
  opens : ∀ limits : FvapiSpec.Store.Limits, limits.Valid →
    Opens (Convert.hash hash) (ceilings limits) s.root.id k0.disk.live (.ok (toState sealed.state))
  allowed : Shape (Convert.hash hash) record name met k0.disk →
    record.initialized = true ∨ ¬ met → AllowedRecoveredState record (toState sealed.state)

end Opened

/-- The descriptors that an opening leaves are those of the store that stands there. -/
theorem _root_.FvapiProof.Store.CrashStands.Frame.desk {honest : Prop} {s : Site} {p : Disk}
    {t : List Open} {top : Open} (frame : Frame honest s p) (shelf : Shelf p.live s.root top t)
    (crew : Crew p.live p.parent s.root.id t)
    (all : ∀ name ∈ spaces, (t.reverse.find? (·.slot == name)).isSome) :
    ∃ tops, Desk t s top tops := by
  obtain ⟨space, tmp, tops, spaces', tmp', desk⟩ := shelf.desk crew all
  refine ⟨tops, desk s frame.parent.symm rfl (funext fun which => ?_) ?_ frame.lock.named⟩
  · have named := (frame.space which).named
    rw [(spaces' which).2.2.1] at named
    have live := (frame.space which).live
    rw [← Option.some.inj named, (spaces' which).2.2.2] at live
    exact (Option.some.inj live).symm
  · have named := frame.tmp.named
    rw [tmp'.2.2.1] at named
    have live := frame.tmp.live
    rw [← Option.some.inj named, tmp'.2.2.2] at live
    exact (Option.some.inj live).symm

section Keeps

variable {hash : Hash} {sick : Prop} {limits : Limits} {name : String} {honest : Prop}
  {record : Acknowledgments} {met : Prop} {k : Kernel} {parent : Nat}
  {root : Fvapi.Sys.Files.RootPath}

theorem opens_keeps (solid : Solid root.name parent k) (held : k.held = []) (free : k.locked = none)
    (component : FvapiSpec.StoreNative.Component root.name)
    (full : ceilings (toLimits limits) = toLimits limits)
    (trust : honest → k.honest = true ∧
      Shape (Convert.hash hash) record root.name met k.disk)
    (there : sick ∨ k.disk.live.binding k.disk.parent root.name = some k.disk.root ∧
      ∃ current, CrashOpening.Openable hash limits k.disk.live k.disk.root current) :
    Keeps hash sick Still (Good Ground) (fun m k' => ∃ sealed s inode t root' top,
      Opened hash root.name honest record met k m k' sealed s inode t root' top)
        (openMachine root limits) k := by
  have at0 : At Ground (openMachine root limits) k [] :=
    ⟨solid.whole, solid.ground, table_empty rfl rfl rfl held free⟩
  refine CrashDemand.instance_keeps at0 ⟨rfl, rfl, rfl⟩ (.inr rfl) rfl ?_
  intro m1 id _ core1 free1 active1 program1 at1
  have root1 : m1.persistence.root = root :=
    core_of core1 (fun m => m.persistence.root) fun _ => rfl
  obtain ⟨above, live, folder⟩ : ∃ above, k.disk.live.inode k.disk.parent = some above ∧
      above.kind = .directory := by
    obtain ⟨node, is, folder, safe⟩ := solid.ground.above
    exact ⟨node, is ▸ safe.live, folder⟩
  refine CrashOpening.opening_keeps (rest := []) kept_ground (fun _ ground => ground.tree) live
    (by rw [root1]; exact component_iff.mp component) (fun id is => ?_)
    (by rw [root1]; exact there.imp_right fun h => ⟨h.1, folder, h.2⟩) at1 ⟨free1, active1.1⟩
    (core_of core1 MachineOf.acquisition fun _ => rfl) (by rw [program1]; rfl) ?_
  · rw [root1] at is
    exact (solid.rooted.live _ is).1
  intro m2 k2 t node top current sealed reads named disk barriers shelf crew all there says
    opened core2 idle2 program2 at2
  rw [root1] at named
  obtain ⟨s, inode, sound, called, same, found, stands⟩ := adopted (honest := honest) solid.whole
    solid.latest solid.ground (solid.rooted.live _ named).1.symm shelf.above.live named there says
    opened trust
  subst same
  have live2 : (synced k s.root).disk.live = k.disk.live := synced_live _ _
  have parent2 : (synced k s.root).disk.parent = k.disk.parent := by
    unfold synced FvapiSpec.StoreNative.barrier
    dsimp only
    repeat' split
    all_goals rfl
  obtain ⟨tops, desk⟩ := stands.frame.desk (by rw [live2]; exact shelf)
    (by rw [live2, parent2]; exact crew) all
  have inv := startup_installed opened
  refine .reach ⟨sealed, s, inode, t, top, tops, program2, ?_, inv, startup_backed opened, sound,
    called, found,
      ⟨at2.whole, ⟨at2.holds, by rw [disk]; exact stands⟩, at2.table⟩, desk, ?_, barriers,
    named, fun limits valid => ?_, fun shape known => ?_⟩
  · exact core_of core2 MachineOf.openedRoot fun _ => rfl
  · rw [disk, live2]
  · obtain ⟨c, only, bound, file⟩ := stands.live
    obtain rfl := List.mem_singleton.mp only
    have := (CrashImage.held_opens (live_held sound stands.frame bound file
      (stands.chosen _ only)) (installed_means inv valid inode)).1
    rw [live2, stands.frame.root] at this
    exact this
  · exact adopted_allowed (solid.rooted.live _ named).1.symm named there says opened full shape
      known

end Keeps

end FvapiProof.Store.CrashOpens
