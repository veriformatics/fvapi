import FvapiProof.Store.CrashJob

/-! U4B, B5: the store's directory on a disk, whatever a power loss picks (contract
`docs/contracts/U4B-native.md` § 4, O2 + O3). `Tree`: no name leads to the trusted parent. `Lasts`:
an object where the store keeps it. `Seat`: one of the store's own directories, or its lock. -/
namespace FvapiProof.Store.CrashStore

open FvapiSpec.Store (Inode replaceInode replaceBinding)
open FvapiSpec.StoreNative (Kernel Call Reply made bound moved rewritten barrier after)
open FvapiProof.Store.NativeKernel FvapiProof.Store.CrashDisk FvapiProof.Store.CrashCalls
  FvapiProof.Store.CrashMoves FvapiProof.Store.CrashPublish FvapiProof.Store.CrashJob

/-- The trusted parent is there + no name leads to it. -/
structure Tree (p : Disk) : Prop where
  live : ∃ node, p.live.inode p.parent = some node
  apart : ∀ directory name, p.live.binding directory name ≠ some p.parent

section Tree

variable {k next : Kernel} {call : Call} {answer : Reply} {p : Disk}

theorem made_disk (k : Kernel) (folder : Inode) (name : String)
    (kind : FvapiSpec.Store.NodeKind) :
    (made k folder name kind).disk.live = replaceBinding (replaceInode k.disk.live
        ⟨k.next, folder.device, kind, []⟩) folder.id name (some k.next) ∧
      (made k folder name kind).disk.parent = k.disk.parent := by
  unfold made
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

/-- No call of the store's leads a name to its parent, a careless one included. -/
theorem change_tree (whole : Whole k.disk k.next) (change : Change k call p)
    (tree : Tree k.disk) : Tree p := by
  obtain ⟨⟨node, live⟩, apart⟩ := tree
  have made' : ∀ {folder : Inode} {label : String} {kind : FvapiSpec.Store.NodeKind},
      Tree (made k folder label kind).disk := by
    intro folder label kind
    obtain ⟨disk, parent⟩ := made_disk k folder label kind
    have fresh : k.disk.parent ≠ k.next := by
      have := whole.inodes _ (inode_some live).1
      rw [(inode_some live).2] at this
      omega
    refine ⟨⟨node, ?_⟩, fun directory name => ?_⟩
    · rw [disk, parent]
      refine (inode_replace _ _ _).trans ?_
      rw [ite_eq_right (by dsimp only; exact fresh)]
      exact live
    · rw [disk, parent, binding_replace]
      split
      · exact fun same => fresh (Option.some.inj same).symm
      · exact apart directory name
  have bound' : ∀ {p : Disk} {parent : Nat} {label : String} {to : Option Nat}, Tree p →
      to ≠ some p.parent → Tree (bound p parent label to) := by
    intro p parent label to tree other
    refine ⟨tree.live, fun directory name => ?_⟩
    rw [bound_live, binding_replace]
    split
    · exact other
    · exact tree.apart directory name
  have here : Tree k.disk := ⟨⟨node, live⟩, apart⟩
  cases change with
  | none => exact here
  | makeDirectory _ _ => exact made'
  | createFile _ _ => exact made'
  | renameNew _ is _ => exact bound' (bound' here (is ▸ apart _ _)) nofun
  | link _ is _ => exact bound' here (is ▸ apart _ _)
  | unlink _ => exact bound' here nofun
  | replace _ is => exact bound' (bound' here (is ▸ apart _ _)) nofun
  | @write file count bytes held old there found regular =>
    refine ⟨?_, apart⟩
    show ∃ node, (replaceInode k.disk.live _).inode k.disk.parent = some node
    rw [inode_replace]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨node, live⟩
  | @sync file node' found _ =>
    have parent : (barrier k.disk node').parent = k.disk.parent := by
      unfold barrier; split <;> rfl
    exact ⟨⟨node, by rw [barrier_live, parent]; exact live⟩,
      fun directory name => by rw [barrier_live, parent]; exact apart directory name⟩

theorem kept_tree : Kept Tree :=
  fun whole _ inside tree => change_tree whole (after_change inside) tree

end Tree

/-- An object where the store keeps it: its shard in its space's directory, its file in the shard, +
both on the disk for good while no barrier has failed. -/
structure Lasts (honest : Prop) (above : Inode) (shard name : String) (bytes : List UInt8)
    (folder : Inode) (inode : Nat) (p : Disk) : Prop where
  named : p.live.binding above.id shard = some folder.id
  live : p.live.inode folder.id = some folder
  kind : folder.kind = .directory
  device : folder.device = above.device
  file : Filed honest folder.id name above.device bytes inode p
  shard : honest → Stays p above.id shard (· = folder.id)
  safe : honest → Safe p folder
  stays : honest → Stays p folder.id name (· = inode)

section Objects

variable {honest : Prop} {above : Inode} {shard name : String} {bytes : List UInt8}

theorem kept_lasts {folder : Inode} {inode : Nat} (shardLasting : ¬ Temporary shard)
    (lasting : ¬ Temporary name) :
    Kept (Lasts honest above shard name bytes folder inode) := by
  intro k next call answer whole careful inside it
  exact ⟨kept_binding shardLasting whole careful inside it.named,
    (kept_node whole careful inside ⟨.inl it.kind, it.live⟩).2, it.kind, it.device,
    kept_filed lasting whole careful inside it.file,
    fun h => kept_stays shardLasting whole careful inside (it.shard h),
    fun h => kept_safe whole careful inside (it.safe h),
    fun h => kept_stays lasting whole careful inside (it.stays h)⟩

/-- The barrier of an object's space covers the name of its shard, too. -/
theorem Lasts.of_placed {k : Kernel} (whole : Whole k.disk k.next)
    (live : k.disk.live.inode above.id = some above) (kind : above.kind = .directory)
    (is : honest → k.honest = true) (placed : Placed honest above shard name bytes k.disk) :
    ∃ folder inode, Lasts honest above shard name bytes folder inode (synced k above).disk := by
  obtain ⟨folder, inode, named, there, directory, device, filed, stays⟩ := placed
  have same := synced_live k above
  have now : honest → (synced k above).disk = barrier k.disk above := fun h => by
    unfold synced
    simp only [is h, ↓reduceIte]
  exact ⟨folder, inode, by rw [same]; exact named, by rw [same]; exact there, directory, device,
    ⟨by rw [same]; exact filed.named, by rw [same]; exact filed.node,
      fun h => by rw [now h]; exact barrier_safe live (filed.safe h)⟩,
    fun h => by rw [now h]; exact barrier_name kind named,
    fun h => by rw [now h]; exact barrier_child whole kind named there directory,
    fun h => by rw [now h]; exact barrier_stays (stays h)⟩

end Objects

/-- A node of the store's own, by its name in the store's directory. -/
structure Seat (honest : Prop) (root : Inode) (name : String) (node : Inode) (p : Disk) :
    Prop where
  named : p.live.binding root.id name = some node.id
  live : p.live.inode node.id = some node
  stays : honest → Stays p root.id name (· = node.id)
  safe : honest → Safe p node

theorem kept_seat {honest : Prop} {root node : Inode} {name : String}
    (lasting : ¬ Temporary name) : Kept (Seat honest root name node) := by
  intro k next call answer whole careful inside it
  exact ⟨kept_binding lasting whole careful inside it.named,
    (kept_node whole careful inside ⟨.inr ⟨root.id, name, lasting, it.named⟩, it.live⟩).2,
    fun h => kept_stays lasting whole careful inside (it.stays h),
    fun h => kept_safe whole careful inside (it.safe h)⟩

end FvapiProof.Store.CrashStore
