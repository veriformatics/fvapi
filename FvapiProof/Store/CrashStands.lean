import FvapiProof.Store.CrashObjects

/-! U4B, B5: a store on a disk, for each CURRENT that a power loss may leave (contract
`docs/contracts/U4B-native.md` § 4, O3). `Frame`: the store's own directories + its lock. `Stands`:
CURRENT leads to one of `picks`, + whatever each of them selects is there. While a CURRENT is
replaced there are two; the root's barrier leaves one. -/
namespace FvapiProof.Store.CrashStands

open Fvapi.Store (ObjectKey Space Hex)
open FvapiSpec.Store (Image Inode replaceInode replaceBinding)
open FvapiSpec.StoreNative (Kernel Call Reply bound moved barrier after)
open FvapiProof.Store.NativeKernel (Whole)
open FvapiProof.Store.CrashDisk FvapiProof.Store.CrashCalls FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashPublish FvapiProof.Store.CrashStore FvapiProof.Store.CrashObjects

/-- What one CURRENT leads to: its file + the objects that it selects. -/
structure Choice where
  inode : Nat
  bytes : List UInt8
  objects : ObjectKey → Fvapi.Store.Bytes → Prop

/-- The nodes of a store that stay the same from its init on. -/
structure Site where
  parent : Nat
  name : String
  root : Inode
  space : Spaces
  tmp : Inode
  lock : Inode
  /-- What the process found as it started. -/
  found : Image

/-- Their kinds, all on one file system. -/
structure Site.Sound (s : Site) : Prop where
  root : s.root.kind = .directory
  space : ∀ space, (s.space space).kind = .directory ∧ (s.space space).device = s.root.device
  tmp : s.tmp.kind = .directory ∧ s.tmp.device = s.root.device
  lock : s.lock.kind = .regular ∧ s.lock.device = s.root.device

/-- The store's own directories + its lock, on the disk for good while no barrier has failed. -/
structure Frame (honest : Prop) (s : Site) (p : Disk) : Prop where
  tree : Tree p
  parent : p.parent = s.parent
  root : p.root = s.root.id
  named : p.live.binding s.parent s.name = some s.root.id
  stays : honest → Stays p s.parent s.name (· = s.root.id)
  live : p.live.inode s.root.id = some s.root
  safe : honest → Safe p s.root
  space : ∀ space, Seat honest s.root (spaceName space) (s.space space) p
  tmp : Seat honest s.root "tmp" s.tmp p
  lock : Seat honest s.root "LOCK" s.lock p
  met : ∀ id, (s.found.inode id).isSome = true → (p.live.inode id).isSome = true

/-- One CURRENT's file + objects. -/
structure Chosen (honest : Prop) (s : Site) (c : Choice) (p : Disk) : Prop where
  file : honest → Safe p ⟨c.inode, s.root.device, .regular, c.bytes⟩
  objects : ∀ key bytes, c.objects key bytes → Holds honest s.space key bytes p

/-- CURRENT leads to one of `picks` now, + after any power loss while no barrier has failed. -/
structure Stands (honest : Prop) (s : Site) (picks : List Choice) (p : Disk) : Prop where
  frame : Frame honest s p
  live : ∃ c ∈ picks, p.live.binding s.root.id "CURRENT" = some c.inode ∧
    p.live.inode c.inode = some ⟨c.inode, s.root.device, .regular, c.bytes⟩
  stays : honest → Stays p s.root.id "CURRENT" fun inode => ∃ c ∈ picks, c.inode = inode
  chosen : ∀ c ∈ picks, Chosen honest s c p

/-- The objects' names are digests. -/
def Choice.Sound (c : Choice) : Prop := ∀ key bytes, c.objects key bytes → Named key

section Kept

variable {honest : Prop} {s : Site} {c : Choice} {picks : List Choice}

theorem space_lasting (space : Space) : ¬ Temporary (spaceName space) := by
  intro temporary
  have := CrashPath.temporary_starts temporary
  cases space <;> exact absurd this (by decide)

theorem plain_lasting {name : String} (other : name.toList.head? ≠ some '.') :
    ¬ Temporary name := fun temporary => other (CrashPath.temporary_starts temporary)

theorem Frame.inner {p : Disk} (frame : Frame honest s p) : s.root.id ≠ p.parent :=
  fun same => frame.tree.apart _ _ (frame.named.trans (congrArg some same))

theorem kept_frame (sound : s.Sound) : Kept (Frame honest s) := by
  intro k next call answer whole careful inside frame
  have beside := change_root careful (after_change inside)
  have here : s.parent = k.disk.parent := frame.parent.symm
  exact ⟨kept_tree whole careful inside frame.tree, beside.2.trans frame.parent,
    beside.1.trans frame.root,
    change_binding careful (.inr here) (after_change inside) frame.named,
    fun h => change_stays whole careful (.inr here) (after_change inside) (frame.stays h),
    (kept_node whole careful inside ⟨.inl sound.root, frame.live⟩).2,
    fun h => kept_safe whole careful inside (frame.safe h),
    fun space => kept_seat (space_lasting space) whole careful inside (frame.space space),
    kept_seat (plain_lasting (by decide)) whole careful inside frame.tmp,
    kept_seat (plain_lasting (by decide)) whole careful inside frame.lock,
    fun id known => (change_live (after_change inside) (frame.met id known)).1⟩

theorem kept_chosen (named : c.Sound) : Kept (Chosen honest s c) := by
  intro k next call answer whole careful inside chosen
  exact ⟨fun h => kept_safe whole careful inside (chosen.file h), fun key bytes is =>
    kept_holds (named key bytes is) whole careful inside (chosen.objects key bytes is)⟩

theorem current_lasting : ¬ Temporary "CURRENT" := plain_lasting (by decide)

theorem kept_stands (sound : s.Sound) (named : ∀ c ∈ picks, c.Sound) :
    Kept (Stands honest s picks) := by
  intro k next call answer whole careful inside stands
  obtain ⟨c, picked, is, node⟩ := stands.live
  exact ⟨kept_frame sound whole careful inside stands.frame,
    ⟨c, picked, kept_binding current_lasting whole careful inside is,
      (kept_node (node := ⟨c.inode, s.root.device, .regular, c.bytes⟩) whole careful inside
        ⟨.inr ⟨s.root.id, "CURRENT", current_lasting, is⟩, node⟩).2⟩,
    fun h => kept_stays current_lasting whole careful inside (stands.stays h),
    fun c picked => kept_chosen (named c picked) whole careful inside (stands.chosen c picked)⟩

end Kept

/-! A name in the store's directory that is none of its own, bound or freed. -/

section Bound

variable {honest : Prop} {s : Site} {c : Choice} {p : Disk} {parent : Nat} {label : String}
  {to : Option Nat}

theorem Filed.bound {folder device inode : Nat} {name : String} {bytes : List UInt8}
    (filed : Filed honest folder name device bytes inode p) (other : name ≠ label) :
    Filed honest folder name device bytes inode (bound p parent label to) :=
  ⟨by rw [bound_live, binding_replace, ite_eq_right fun same : _ ∧ name = _ => other same.2]
      exact filed.named, filed.node, fun h => bound_safe (filed.safe h)⟩

theorem Seat.bound {root node : Inode} {name : String} (seat : Seat honest root name node p)
    (other : name ≠ label) : Seat honest root name node (bound p parent label to) :=
  ⟨by rw [bound_live, binding_replace, ite_eq_right fun same : _ ∧ name = _ => other same.2]
      exact seat.named, seat.live,
    fun h => bound_stays (seat.stays h) (.inl fun same => other same.2),
    fun h => bound_safe (seat.safe h)⟩

theorem Holds.bound {above : Spaces} {key : ObjectKey} {bytes : Fvapi.Store.Bytes}
    (holds : Holds honest above key bytes p) (shard : shardName key ≠ label)
    (file : fileName key ≠ label) : Holds honest above key bytes (bound p parent label to) := by
  obtain ⟨folder, inode, it⟩ := holds
  exact ⟨folder, inode, by
      rw [bound_live, binding_replace, ite_eq_right fun same : _ ∧ shardName key = _ =>
        shard same.2]
      exact it.named, it.live, it.kind, it.device, Filed.bound it.file file,
    fun h => bound_stays (it.shard h) (.inl fun same => shard same.2),
    fun h => bound_safe (it.safe h),
    fun h => bound_stays (it.stays h) (.inl fun same => file same.2)⟩

theorem Frame.bound (frame : Frame honest s p) (inner : parent ≠ s.parent)
    (space : ∀ space, spaceName space ≠ label) (tmp : "tmp" ≠ label) (lock : "LOCK" ≠ label)
    (away : to ≠ some p.parent) : Frame honest s (bound p parent label to) where
  tree := ⟨frame.tree.live, fun directory name => by
    rw [bound_live, binding_replace]
    split
    · exact away
    · exact frame.tree.apart directory name⟩
  parent := frame.parent
  root := frame.root
  named := by
    rw [bound_live, binding_replace, ite_eq_right fun same : s.parent = _ ∧ _ => inner same.1.symm]
    exact frame.named
  stays := fun h => bound_stays (frame.stays h) (.inl fun same => inner same.1.symm)
  live := frame.live
  safe := fun h => bound_safe (frame.safe h)
  space := fun is => Seat.bound (frame.space is) (space is)
  tmp := Seat.bound frame.tmp tmp
  lock := Seat.bound frame.lock lock
  met := frame.met

theorem Chosen.bound (chosen : Chosen honest s c p) (named : c.Sound)
    (label' : ∀ n, 0 < n → ¬ Hex n label) : Chosen honest s c (bound p parent label to) :=
  ⟨fun h => bound_safe (chosen.file h), fun key bytes is =>
    Holds.bound (chosen.objects key bytes is)
      (fun same => label' 2 (by decide) (same ▸ (named key bytes is).shard))
      (fun same => label' 62 (by decide) (same ▸ (named key bytes is).file))⟩

end Bound

end FvapiProof.Store.CrashStands
