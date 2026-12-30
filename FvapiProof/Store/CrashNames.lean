import FvapiProof.Store.CrashDisk

/-! U4B, B5: the names that a run adds to the disk (contract `docs/contracts/U4B-native.md` § 4):
how a run whose storage works knows that the next name is free. -/
namespace FvapiProof.Store.CrashNames

open FvapiSpec.Store (Image Inode NodeKind replaceBinding replaceInode)
open FvapiSpec.StoreNative (Kernel bound made)
open FvapiProof.Store.NativeKernel (Whole)
open FvapiProof.Store.CrashDisk

/-- Each name is an old one or one of these. -/
def Adds (new : Nat → String → Prop) (old image : Image) : Prop :=
  ∀ folder label inode, image.binding folder label = some inode →
    old.binding folder label = some inode ∨ new folder label

/-- One name in one directory. -/
def One (directory : Nat) (name : String) (folder : Nat) (label : String) : Prop :=
  folder = directory ∧ label = name

section Adds

variable {new new' : Nat → String → Prop} {old mid image : Image}

theorem Adds.same (is : image.bindings = old.bindings) : Adds new old image := by
  intro folder label inode named
  unfold FvapiSpec.Store.Image.binding at named ⊢
  rw [is] at named
  exact .inl named

theorem Adds.trans (first : Adds new old mid) (second : Adds new' mid image) :
    Adds (fun folder label => new folder label ∨ new' folder label) old image := by
  intro folder label inode named
  rcases second folder label inode named with before | here
  · exact (first folder label inode before).imp_right .inl
  · exact .inr (.inr here)

/-- A name that was there for a while alone does not count. -/
theorem Adds.less (adds : Adds new old image) (less : ∀ folder label, new folder label →
    image.binding folder label = none ∨ new' folder label) : Adds new' old image := by
  intro folder label inode named
  rcases adds folder label inode named with before | here
  · exact .inl before
  · rcases less folder label here with gone | here
    · rw [gone] at named
      cases named
    · exact .inr here

/-- A name that is neither old nor new is free. -/
theorem Adds.free {folder : Nat} {label : String} (adds : Adds new old image)
    (before : old.binding folder label = none) (other : ¬ new folder label) :
    image.binding folder label = none := by
  cases named : image.binding folder label with
  | none => rfl
  | some inode =>
    rcases adds folder label inode named with is | is
    · rw [before] at is
      cases is
    · exact absurd is other

end Adds

section Calls

variable {p : FvapiSpec.Store.Persistence} {k : Kernel} {directory : Nat} {name : String}
  {folder : Inode} {kind : NodeKind}

theorem bound_adds {to : Option Nat} :
    Adds (One directory name) p.live (bound p directory name to).live := by
  intro folder label inode named
  rw [bound_live, binding_replace] at named
  split at named
  · next is => exact .inr is
  · exact .inl named

theorem bound_gone : (bound p directory name none).live.binding directory name = none := by
  rw [bound_live, binding_replace, ite_eq_left ⟨rfl, rfl⟩]

theorem made_image : (made k folder name kind).disk.live = replaceBinding (replaceInode k.disk.live
    ⟨k.next, folder.device, kind, []⟩) folder.id name (some k.next) := by
  unfold made
  dsimp only
  split <;> rfl

theorem made_adds : Adds (One folder.id name) k.disk.live (made k folder name kind).disk.live := by
  intro folder label inode named
  rw [made_image, binding_replace] at named
  split at named
  · next is => exact .inr is
  · exact .inl named

theorem made_new : (made k folder name kind).disk.live.binding folder.id name = some k.next ∧
    (made k folder name kind).disk.live.inode k.next =
      some ⟨k.next, folder.device, kind, []⟩ := by
  rw [made_image, binding_replace, ite_eq_left ⟨rfl, rfl⟩]
  refine ⟨rfl, (inode_replace _ _ _).trans ?_⟩
  rw [ite_eq_left rfl]

/-- A number still to come has no names below it. -/
theorem next_empty (whole : Whole k.disk k.next) (label : String) :
    k.disk.live.binding k.next label = none := by
  unfold FvapiSpec.Store.Image.binding
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro binding inside is
  have less := whole.owners binding inside
  simp only [Bool.and_eq_true, beq_iff_eq] at is
  omega

/-- A directory made just now is empty. -/
theorem made_empty (whole : Whole k.disk k.next) (other : folder.id ≠ k.next) (label : String) :
    (made k folder name kind).disk.live.binding k.next label = none :=
  made_adds.free (next_empty whole label) fun is => other is.1.symm

end Calls

end FvapiProof.Store.CrashNames
