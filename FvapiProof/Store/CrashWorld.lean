import FvapiProof.Store.CrashAdopt
import FvapiProof.Store.CrashRecord
import FvapiProof.Store.CrashStage

/-! U4B, B5: what a history keeps, whatever runs in it (contract `docs/contracts/U4B-native.md` § 4,
O2–O4). `Solid`: the disk + the kernel's own numbers, through every call, every end of a process +
every power loss. The other lemmas keep a disk's `Shape` through the calls that a run may issue. -/
namespace FvapiProof.Store.CrashWorld

open FvapiSpec.Store (Image Acknowledgments AllowedRecoveredState)
open FvapiSpec.StoreNative (Kernel Call Reply Proper Beside after changes ended started PowerLoss
  Distinct Guarded)
open FvapiSpec.StoreModel (toState toBytes)
open FvapiProof.Store.NativeKernel (Whole after_steps started_whole powerLoss_whole)
open FvapiProof.Store.CrashDisk FvapiProof.Store.CrashCalls FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashTurn FvapiProof.Store.CrashClose FvapiProof.Store.CrashStands
  FvapiProof.Store.CrashUnborn FvapiProof.Store.CrashStill FvapiProof.Store.CrashShape

/-- What no step of a history takes away; `name` = the store's own in its parent. -/
structure Solid (name : String) (parent : Nat) (k : Kernel) : Prop where
  whole : Whole k.disk k.next
  latest : Latest k.disk
  ground : Ground k.disk
  rooted : Rooted name k.disk
  alive : Alive k
  parent : k.disk.parent = parent

section Solid

variable {name : String} {parent : Nat} {k next : Kernel} {call : Call} {answer : Reply}

theorem change_parent {p : Disk} (change : Change k call p) : p.parent = k.disk.parent := by
  cases change with
  | sync =>
    unfold FvapiSpec.StoreNative.barrier
    split <;> rfl
  | makeDirectory => exact (CrashStore.made_disk _ _ _ _).2
  | createFile => exact (CrashStore.made_disk _ _ _ _).2
  | _ => rfl

theorem Solid.after (solid : Solid name parent k) (proper : Proper name k call)
    (inside : next ∈ after k call answer) : Solid name parent next where
  whole := (after_steps solid.whole inside).2
  latest := change_latest solid.whole (after_change inside) solid.latest
  ground := change_ground solid.whole (after_change inside) solid.ground
  rooted := change_rooted solid.whole proper (after_change inside) solid.rooted
  alive := after_alive solid.alive inside
  parent := (change_parent (after_change inside)).trans solid.parent

/-- The process ends. -/
theorem Solid.ended (solid : Solid name parent k) : Solid name parent (ended k) where
  whole := solid.whole
  latest := solid.latest
  ground := solid.ground
  rooted := solid.rooted
  alive := ⟨solid.alive.parent, fun held inside => by cases inside⟩
  parent := solid.parent

theorem _root_.FvapiProof.Store.CrashUnborn.Ground.alive {p : Disk} (ground : Ground p) :
    (p.live.inode p.parent).isSome = true := by
  obtain ⟨node, id, _, safe⟩ := ground.above
  rw [← id, safe.live]
  rfl

theorem Solid.lost (solid : Solid name parent k) (lost : PowerLoss k next) :
    Solid name parent next := by
  have whole := powerLoss_whole solid.whole lost
  obtain ⟨image, crash, _, rfl⟩ := lost
  have ground := ground_lost (next := k.next) solid.ground crash
  exact ⟨whole, started_latest (next := k.next), ground,
    rooted_lost (next := k.next) solid.rooted crash,
    ⟨ground.alive, fun held inside => by cases inside⟩, solid.parent⟩

end Solid

/-! The disk in the words of the record. -/

section Shapes

variable {hash : FvapiSpec.Store.Hash} {record : Acknowledgments} {name : String} {met : Prop}
  {k next : Kernel} {call : Call} {answer : Reply}

/-- Once the store has answered, a call that is careful leaves it as the record says. -/
theorem known_shape (known : record.initialized = true) (whole : Whole k.disk k.next)
    (careful : Careful k call) (inside : next ∈ after k call answer)
    (shape : Shape hash record name met k.disk) : Shape hash record name met next.disk := by
  cases shape with
  | unborn first => rw [known] at first; cases first
  | young first => rw [known] at first; cases first
  | foreign first => rw [known] at first; cases first
  | stands sound is fit stands =>
    exact .stands sound is fit
      (kept_stands sound (fun c picked => (fit c picked).sound) whole careful inside stands)

/-- What an init asks for where the store's name is taken: nothing that changes, but once the
directory that is there. -/
def Barred (name : String) (k : Kernel) (call : Call) : Prop :=
  changes call = false ∨ ∃ directory, call = .makeDirectory directory name ∧ Beside k directory

instance : Quiet (Barred name) := ⟨.inl⟩

/-- It changes nothing. -/
theorem barred_same (taken : (k.disk.live.binding k.disk.parent name).isSome = true)
    (barred : Barred name k call) (inside : next ∈ after k call answer) :
    next.disk = k.disk ∨ changes call = false := by
  rcases barred with quiet | ⟨directory, rfl, folder, there, own⟩
  · exact .inr quiet
  · refine .inl ?_
    have change := after_change inside
    generalize next.disk = p at change ⊢
    cases change with
    | none => rfl
    | makeDirectory there' free =>
      rw [there] at there'
      cases there'
      rw [own] at free
      rw [free] at taken
      cases taken

/-- The name stays taken. -/
theorem barred_taken (taken : (k.disk.live.binding k.disk.parent name).isSome = true)
    (barred : Barred name k call) (inside : next ∈ after k call answer) :
    (next.disk.live.binding next.disk.parent name).isSome = true := by
  rcases barred_same taken barred inside with same | quiet
  · rw [same]
    exact taken
  · have change := after_change inside
    rw [quiet_live quiet change, change_parent change]
    exact taken

theorem barred_shape (whole : Whole k.disk k.next)
    (taken : (k.disk.live.binding k.disk.parent name).isSome = true) (barred : Barred name k call)
    (inside : next ∈ after k call answer) (shape : Shape hash record name met k.disk) :
    Shape hash record name met next.disk := by
  rcases barred_same taken barred inside with same | quiet
  · rw [same]
    exact shape
  · exact quiet_shape whole quiet inside shape

end Shapes

section Fits

open FvapiSpec.Store.Formats
open FvapiProof.Store.WriterInstalled (Installed)
open FvapiProof.Store.CrashClosure

/-- An installed root's CURRENT stands for its state. -/
theorem fit_installed {hash : Fvapi.Store.Hash} {root : Fvapi.Store.SealedRoot}
    {record : Acknowledgments} (inv : Installed hash root)
    (allowed : AllowedRecoveredState record (toState root.state)) (inode : Nat) :
    Fit (Convert.hash hash) record ⟨inode, root.current.data.toList, closureOf root⟩ :=
  ⟨closure_named inv.live, _, allowed, fun _ valid => installed_means inv valid inode⟩

end Fits

end FvapiProof.Store.CrashWorld
