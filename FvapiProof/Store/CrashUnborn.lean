import FvapiProof.Store.CrashReplace

/-! U4B, B5: the disk under a store that is being made (contract `docs/contracts/U4B-native.md` § 4,
O2 + O3). `Ground`: the trusted parent is there for good + no name ever leads to it. `Unborn`:
wherever the store's name may lead, there is no CURRENT. `Founded`: the store's directory as its
init made it. `Young`: CURRENT is there for the first time, a power loss may still take its name
away. -/
namespace FvapiProof.Store.CrashUnborn

open FvapiSpec.Store (Inode Image CrashImage replaceInode replaceBinding)
open FvapiSpec.StoreNative (Kernel Call Reply made created bound moved rewritten barrier started)
open FvapiProof.Store.NativeKernel (Whole inode_some node_live folder_some)
open FvapiProof.Store.CrashDisk FvapiProof.Store.CrashCalls FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashStore FvapiProof.Store.CrashObjects FvapiProof.Store.CrashStands
  FvapiProof.Store.CrashPath

theorem _root_.FvapiProof.Store.CrashDisk.May.and {p : Disk} {directory : Nat} {name : String}
    {one two : Nat → Prop} (first : May p directory name one) (second : May p directory name two) :
    May p directory name fun inode => one inode ∧ two inode where
  live inode is := ⟨first.live inode is, second.live inode is⟩
  all window inside here version picked inode is :=
    ⟨first.all window inside here version picked inode is,
      second.all window inside here version picked inode is⟩

/-- The trusted parent is on the disk for good, and in no version of a directory a name leads to it.
-/
structure Ground (p : Disk) : Prop where
  above : ∃ node, node.id = p.parent ∧ node.kind = .directory ∧ Safe p node
  apart : ∀ directory name, May p directory name (· ≠ p.parent)

theorem Ground.tree {p : Disk} (ground : Ground p) : Tree p := by
  obtain ⟨node, is, _, safe⟩ := ground.above
  exact ⟨⟨node, is ▸ safe.live⟩, fun directory name same =>
    (ground.apart directory name).live _ same rfl⟩

section Made

variable {k : Kernel} {folder : Inode} {label : String} {kind : FvapiSpec.Store.NodeKind}
  {directory : Nat} {name : String} {among : Nat → Prop}

theorem made_may (may : May k.disk directory name among)
    (kept : ¬ (directory = folder.id ∧ name = label) ∨ among k.next) :
    May (made k folder label kind).disk directory name among := by
  have := bound_may (parent := folder.id) (label := label) (to := some k.next)
    (created_may (node := ⟨k.next, folder.device, kind, []⟩) may)
    (kept.imp_right fun good inode is => Option.some.inj is ▸ good)
  unfold made
  dsimp only
  split
  · exact ⟨this.live, this.all⟩
  · exact this

theorem made_safe {node : Inode} (whole : Whole k.disk k.next) (safe : Safe k.disk node) :
    Safe (made k folder label kind).disk node := by
  have := bound_safe (parent := folder.id) (label := label) (to := some k.next)
    (created_safe (node := ⟨k.next, folder.device, kind, []⟩) whole rfl safe)
  unfold made
  dsimp only
  split
  · exact ⟨this.live, this.window⟩
  · exact this

theorem made_live {node : Inode} (whole : Whole k.disk k.next)
    (live : k.disk.live.inode node.id = some node) :
    (made k folder label kind).disk.live.inode node.id = some node := by
  rw [(made_disk k folder label kind).1]
  refine (inode_replace _ _ _).trans ?_
  have := whole.inodes _ (inode_some live).1
  rw [ite_eq_right (by dsimp only; omega)]
  exact live

end Made

section Ground

variable {k next : Kernel} {call : Call} {answer : Reply} {p : Disk}

theorem Ground.made (ground : Ground k.disk) (whole : Whole k.disk k.next) {folder : Inode}
    {label : String} {kind : FvapiSpec.Store.NodeKind} : Ground (made k folder label kind).disk :=
      by
  obtain ⟨⟨node, is, directory, safe⟩, apart⟩ := ground
  have parent := (made_disk k folder label kind).2
  refine ⟨⟨node, by rw [parent]; exact is, directory, made_safe whole safe⟩, fun above name => ?_⟩
  rw [parent]
  refine made_may (apart above name) (.inr ?_)
  have := whole.inodes _ (inode_some safe.live).1
  omega

/-- No call takes the ground away, a careless one included. -/
theorem change_ground (whole : Whole k.disk k.next) (change : Change k call p)
    (ground : Ground k.disk) : Ground p := by
  have tree := ground.tree
  have made' : ∀ {folder : Inode} {label : String} {kind : FvapiSpec.Store.NodeKind},
      Ground (made k folder label kind).disk := ground.made whole
  obtain ⟨⟨node, is, kind, safe⟩, apart⟩ := ground
  have bound' : ∀ {p : Disk} {parent : Nat} {label : String} {to : Option Nat},
      (∃ node, node.id = p.parent ∧ node.kind = .directory ∧ Safe p node) →
      (∀ directory name, May p directory name (· ≠ p.parent)) → to ≠ some p.parent →
      Ground (bound p parent label to) := by
    rintro p parent label to ⟨node, is, kind, safe⟩ apart other
    exact ⟨⟨node, is, kind, bound_safe safe⟩, fun directory name =>
      bound_may (apart directory name) (.inr fun inode same here => other (here ▸ same))⟩
  have here : ∃ node, node.id = k.disk.parent ∧ node.kind = .directory ∧ Safe k.disk node :=
    ⟨node, is, kind, safe⟩
  cases change with
  | none => exact ⟨here, apart⟩
  | makeDirectory _ _ => exact made'
  | createFile _ _ => exact made'
  | @renameNew directory inode source target folder _ is _ =>
    have half : Ground (bound k.disk folder.id target (some inode)) :=
      bound' here apart (is ▸ tree.apart _ _)
    exact bound' half.above half.apart nofun
  | link _ is _ => exact bound' here apart (is ▸ tree.apart _ _)
  | unlink _ => exact bound' here apart nofun
  | @replace directory inode source target folder _ is =>
    have half : Ground (bound k.disk folder.id target (some inode)) :=
      bound' here apart (is ▸ tree.apart _ _)
    exact bound' half.above half.apart nofun
  | @write file count bytes held old there found regular =>
    refine ⟨⟨node, is, kind, rewritten_safe safe fun same => ?_⟩, fun directory name =>
      rewritten_may (apart directory name)⟩
    have live := safe.live
    rw [show node.id = old.id from same, node_live found] at live
    rw [Option.some.inj live, kind] at regular
    cases regular
  | @sync file node' found _ =>
    have parent : (barrier k.disk node').parent = k.disk.parent := by
      unfold barrier; split <;> rfl
    exact ⟨⟨node, by rw [parent]; exact is, kind, barrier_safe (node_live found) safe⟩,
      fun directory name => by rw [parent]; exact barrier_may (apart directory name)⟩

theorem kept_ground : Kept Ground :=
  fun whole _ inside ground => change_ground whole (after_change inside) ground

end Ground

/-- Wherever the store's name may lead, there is no CURRENT, whatever a power loss picks. -/
def Unborn (name : String) (p : Disk) : Prop :=
  May p p.parent name fun root => May p root "CURRENT" fun _ => False

/-- The store's directory as its init made it: no CURRENT was ever in it. -/
structure Founded (parent : Nat) (name : String) (root : Inode) (p : Disk) : Prop where
  above : p.parent = parent
  own : p.root = root.id
  named : p.live.binding parent name = some root.id
  live : p.live.inode root.id = some root
  bare : May p root.id "CURRENT" fun _ => False

section Unborn

variable {name : String} {k : Kernel} {folder : Inode}

theorem kept_unborn : Kept (Unborn name) := by
  intro k next call answer whole careful inside unborn
  have change := after_change inside
  have beside := change_may careful (.inr rfl) change unborn
  unfold Unborn
  rw [(change_root careful change).2]
  exact beside.wider fun root bare => change_may careful (.inl rfl) change bare

theorem kept_founded {parent : Nat} {root : Inode} (kind : root.kind = .directory) :
    Kept (Founded parent name root) := by
  intro k next call answer whole careful inside founded
  have change := after_change inside
  have beside := change_root careful change
  exact ⟨beside.2.trans founded.above, beside.1.trans founded.own,
    change_binding careful (.inr founded.above.symm) change founded.named,
    (kept_node whole careful inside ⟨.inl kind, founded.live⟩).2,
    change_may careful (.inl rfl) change founded.bare⟩

/-- The store's directory made: still nothing is under CURRENT's name. -/
theorem Unborn.made (whole : Whole k.disk k.next) (ground : Ground k.disk)
    (unborn : Unborn name k.disk) (there : folder ∈ k.disk.live.inodes)
    (here : folder.id = k.disk.parent) {kind : FvapiSpec.Store.NodeKind} :
    Unborn name (made k folder name kind).disk := by
  have fresh : k.next ≠ folder.id := by
    have := whole.inodes _ there
    omega
  unfold Unborn
  rw [(made_disk k folder name kind).2]
  refine made_may ((unborn.and (ground.apart _ _)).wider fun root ⟨bare, apart⟩ =>
    made_may bare (.inl fun same => apart (same.1.trans here))) (.inr ?_)
  exact made_may (fresh_may whole) (.inl fun same => fresh same.1)

theorem made_founded (whole : Whole k.disk k.next) (there : folder ∈ k.disk.live.inodes)
    (here : folder.id = k.disk.parent) : Founded k.disk.parent name
      ⟨k.next, folder.device, .directory,
        []⟩ (FvapiSpec.StoreNative.made k folder name .directory).disk
    where
  above := (made_disk k folder name .directory).2
  own := by
    unfold FvapiSpec.StoreNative.made
    dsimp only
    rw [ite_eq_left here]
  named := by
    rw [(made_disk k folder name .directory).1, binding_replace, ite_eq_left ⟨here.symm, rfl⟩]
  live := by
    rw [(made_disk k folder name .directory).1]
    exact (inode_replace _ _ _).trans (ite_eq_left rfl)
  bare := made_may (fresh_may whole) (.inl fun same => by
    have := whole.inodes _ there
    have := same.1
    dsimp only at this
    omega)

end Unborn

/-- CURRENT is there for the first time: it leads to its file or, after a power loss, nowhere. -/
structure Young (honest : Prop) (s : Site) (c : Choice) (p : Disk) : Prop where
  frame : Frame honest s p
  named : p.live.binding s.root.id "CURRENT" = some c.inode
  live : p.live.inode c.inode = some ⟨c.inode, s.root.device, .regular, c.bytes⟩
  may : May p s.root.id "CURRENT" (· = c.inode)
  chosen : Chosen honest s c p

section Young

variable {honest : Prop} {s : Site} {c : Choice} {p : Disk} {temp : String}

theorem kept_young (sound : s.Sound) (named : c.Sound) : Kept (Young honest s c) := by
  intro k next call answer whole careful inside young
  exact ⟨kept_frame sound whole careful inside young.frame,
    kept_binding current_lasting whole careful inside young.named,
    (kept_node (node := ⟨c.inode, s.root.device, .regular, c.bytes⟩) whole careful inside
      ⟨.inr ⟨s.root.id, "CURRENT", current_lasting, young.named⟩, young.live⟩).2,
    kept_current whole careful inside young.may,
    kept_chosen named whole careful inside young.chosen⟩

/-- CURRENT linked to its file: nothing else of the store's has moved. -/
theorem Young.linked (frame : Frame honest s p) (chosen : Chosen honest s c p) (named : c.Sound)
    (bare : May p s.root.id "CURRENT" fun _ => False)
    (source : p.live.binding s.root.id temp = some c.inode)
    (node : p.live.inode c.inode = some ⟨c.inode, s.root.device, .regular, c.bytes⟩) :
    Young honest s c (bound p s.root.id "CURRENT" (some c.inode)) where
  frame := Frame.bound frame
    (fun same => frame.inner (same.trans frame.parent.symm))
      (fun space => by cases space <;> decide)
    (by decide) (by decide) fun same => frame.tree.apart _ _ (source.trans same)
  named := by rw [bound_live, binding_replace, ite_eq_left ⟨rfl, rfl⟩]
  live := node
  may := bound_may (bare.wider nofun) (.inr fun _ is => (Option.some.inj is).symm)
  chosen := Chosen.bound chosen named fun _ _ hex =>
    hex_free hex (c := 'C') (by decide) (by decide)

/-- Its temporary name freed in the same call. -/
theorem Young.renamed (young : Young honest s c p) (named : c.Sound) (temporary : Temporary temp) :
    Young honest s c (bound p s.root.id temp none) := by
  have lasting : ∀ {name : String}, ¬ Temporary name → name ≠ temp :=
    fun lasting same => lasting (same ▸ temporary)
  exact {
    frame := Frame.bound young.frame
      (fun same => young.frame.inner (same.trans young.frame.parent.symm))
      (fun space => lasting (space_lasting space)) (lasting (plain_lasting (by decide)))
      (lasting (plain_lasting (by decide))) nofun
    named := by
      rw [bound_live, binding_replace,
        ite_eq_right fun same : _ ∧ _ => lasting current_lasting same.2]
      exact young.named
    live := young.live
    may := bound_may young.may (.inr nofun)
    chosen := Chosen.bound young.chosen named fun _ _ hex => hex_lasting hex temporary }

/-- The root's barrier behind it: CURRENT stays. -/
theorem Young.covered {k : Kernel} (young : Young honest s c (synced k s.root).disk)
    (kind : s.root.kind = .directory) (is : honest → k.honest = true) :
    Stands honest s [c] (synced k s.root).disk where
  frame := young.frame
  live := ⟨c, List.mem_cons_self, young.named, young.live⟩
  stays := fun h => by
    have named := young.named
    rw [synced_live] at named
    show Stays (if k.honest then barrier k.disk s.root else k.disk) _ _ _
    rw [ite_eq_left (is h)]
    exact (barrier_name kind named).wider fun inode same => ⟨c, List.mem_cons_self, same.symm⟩
  chosen := fun other picked => by
    rw [List.mem_singleton.mp picked]
    exact young.chosen

end Young

end FvapiProof.Store.CrashUnborn
