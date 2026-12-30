import FvapiProof.Store.CrashUnborn

/-! U4B, B5: what every disk of a history keeps, whatever runs on it (contract
`docs/contracts/U4B-native.md` § 4, O2 + O3). `Latest`: a directory's last version is what is there
now. `Rooted`: the store's name leads to the store's root or, while nothing stands under it,
nowhere, whatever a power loss picks. `Still`: nothing waits for a barrier, a power loss leaves what
is there. -/
namespace FvapiProof.Store.CrashStill

open FvapiSpec.Store (Inode Image CrashImage Binding FileWindow DirectoryWindow)
open FvapiSpec.StoreNative (Kernel Call Proper Top Inner made created bound rewritten barrier
  started after changes)
open FvapiProof.Store.NativeKernel (Whole inode_some node_live folder_some)
open FvapiProof.Store.CrashDisk FvapiProof.Store.CrashCalls FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashUnborn

/-! A machine that has just started. -/

section Started

variable {image : Image} {parent root next directory : Nat} {name : String} {among : Nat → Prop}

/-- After a start a name leads where the image leads it, whatever the next power loss picks. -/
theorem started_may (is : ∀ inode, image.binding directory name = some inode → among inode) :
    May (started parent root next image).disk directory name among where
  live := is
  all window inside here version picked inode there := by
    obtain ⟨node, _, rfl⟩ := List.mem_map.mp inside
    rcases List.mem_cons.mp picked with rfl | later
    · rw [within_live] at there
      exact is inode (here ▸ there)
    · cases later

theorem started_stays {node : Inode} (there : image.inode directory = some node)
    (kind : node.kind = .directory) {inode : Nat}
    (is : image.binding directory name = some inode) (good : among inode) :
    Stays (started parent root next image).disk directory name among where
  live := ⟨inode, is, good⟩
  window := by
    obtain ⟨inside, id⟩ := NativeKernel.inode_some there
    exact ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨inside, by simpa using kind⟩), id⟩
  all window inside here version picked := by
    obtain ⟨node, _, rfl⟩ := List.mem_map.mp inside
    rcases List.mem_cons.mp picked with rfl | later
    · have here : node.id = directory := here
      exact ⟨inode, by rw [within_live, here]; exact is, good⟩
    · cases later

theorem started_safe {node : Inode} (there : image.inode node.id = some node) :
    Safe (started parent root next image).disk node where
  live := there
  window := List.mem_map_of_mem (f := fun node : Inode =>
    (⟨node.id, some node, []⟩ : FvapiSpec.Store.FileWindow)) (NativeKernel.inode_some there).1

end Started

/-- What careful calls keep, a barrier keeps. -/
theorem kept_synced {holds : Disk → Prop} (closed : Kept holds) {k : Kernel} {node : Inode}
    (whole : Whole k.disk k.next) (live : k.disk.live.inode node.id = some node)
    (here : holds k.disk) : holds (synced k node).disk := by
  let through : Kernel := { k with held := [⟨0, node.id, 0⟩] }
  have there : through.node 0 = some node := by
    simp only [Kernel.node, Kernel.descriptor, through, List.find?_cons, beq_self_eq_true,
      Option.bind_some]
    exact live
  refine closed (k := through) (call := .sync 0) (answer := .done) (next := synced through node)
    whole trivial ?_ here
  simp only [after, there, synced, List.mem_singleton]
  split <;> rfl

/-! What a directory's versions end with. -/

/-- The last version of a directory. -/
def last (window : DirectoryWindow) : List Binding :=
  (window.stable :: window.pending).getLast (List.cons_ne_nil _ _)

/-- It is what is there now. -/
def Latest (p : Disk) : Prop :=
  ∀ window ∈ p.directories, ∀ name, within (last window) name = p.live.binding window.directory name

section Latest

variable {k next : Kernel} {call : Call} {p : Disk} {directory : Nat} {name : String}
  {among : Nat → Prop}

theorem started_latest {parent root next : Nat} {image : Image} :
    Latest (started parent root next image).disk := by
  intro window inside name
  obtain ⟨node, _, rfl⟩ := List.mem_map.mp inside
  exact within_live _ _ _

private theorem bound_latest {label : String} {to : Option Nat} (latest : Latest p) :
    Latest (bound p directory label to) := by
  intro window inside name
  rcases List.mem_append.mp inside with other | this
  · obtain ⟨inside, other⟩ := List.mem_filter.mp other
    have apart : window.directory ≠ directory := by simpa using other
    rw [latest window inside, bound_live, binding_replace, ite_eq_right fun h => apart h.1]
  · obtain ⟨old, there, rfl⟩ := List.mem_map.mp this
    have here : old.directory = directory := by simpa using (List.mem_filter.mp there).2
    have newest : last { old with pending := old.pending ++
        [(bound p directory label to).live.bindings.filter fun binding => binding.parent ==
          directory] } = (bound p directory label to).live.bindings.filter fun binding =>
            binding.parent == directory := by
      simp only [last, ← List.cons_append]
      exact List.getLast_concat
    exact (congrArg (within · name) newest).trans (by rw [within_live, here])

private theorem created_latest {node : Inode} {next : Nat} (whole : Whole p next)
    (fresh : node.id = next) (latest : Latest p) : Latest (created p node) := by
  intro window inside name
  rcases List.mem_append.mp inside with old | new
  · exact latest window old name
  · split at new
    · obtain rfl := List.mem_singleton.mp new
      show none = p.live.binding node.id name
      cases is : p.live.binding node.id name with
      | none => rfl
      | some inode =>
        exact ((fresh_may (name := name) (among := fun _ => False) whole).live inode
          (fresh ▸ is)).elim
    · cases new

private theorem made_latest {folder : Inode} {label : String} {kind : FvapiSpec.Store.NodeKind}
    (whole : Whole k.disk k.next) (latest : Latest k.disk) :
    Latest (made k folder label kind).disk := by
  have := bound_latest (directory := folder.id) (label := label) (to := some k.next)
    (created_latest (node := ⟨k.next, folder.device, kind, []⟩) whole rfl latest)
  unfold made
  dsimp only
  split <;> exact this

private theorem barrier_latest {node : Inode} (latest : Latest p) : Latest (barrier p node) := by
  intro window inside name
  rw [barrier_live]
  unfold barrier at inside
  split at inside
  · rcases List.mem_append.mp inside with old | new
    · exact latest window (List.mem_filter.mp old).1 name
    · obtain rfl := List.mem_singleton.mp new
      exact within_live _ _ _
  · exact latest window inside name

theorem change_latest (whole : Whole k.disk k.next) (change : Change k call p)
    (latest : Latest k.disk) : Latest p := by
  cases change with
  | none => exact latest
  | makeDirectory _ _ => exact made_latest whole latest
  | createFile _ _ => exact made_latest whole latest
  | renameNew _ _ _ => exact bound_latest (bound_latest latest)
  | link _ _ _ => exact bound_latest latest
  | unlink _ => exact bound_latest latest
  | replace _ _ => exact bound_latest (bound_latest latest)
  | write _ _ _ => exact latest
  | sync _ _ => exact barrier_latest latest

/-- Where no version of a directory waits for a barrier, each name in it stays. -/
theorem Latest.stays (latest : Latest p)
    (there : ∃ window ∈ p.directories, window.directory = directory)
    (clean : ∀ window ∈ p.directories, window.directory = directory → window.pending = [])
    {inode : Nat} (is : p.live.binding directory name = some inode) (good : among inode) :
    Stays p directory name among where
  live := ⟨inode, is, good⟩
  window := there
  all window inside here version picked := by
    have only := clean window inside here
    rw [only, List.mem_singleton] at picked
    have := latest window inside name
    rw [here, is] at this
    refine ⟨inode, ?_, good⟩
    rw [← this, picked]
    simp only [last, only, List.getLast_singleton]

end Latest

/-! Where the store's name leads. -/

/-- Wherever the store's name leads, it is to the root, and it does so now. -/
def Rooted (name : String) (p : Disk) : Prop :=
  May p p.parent name fun inode => inode = p.root ∧ p.live.binding p.parent name = some inode

section Rooted

variable {k next : Kernel} {call : Call} {p : Disk} {name : String}

/-- A file system as a history finds it. -/
theorem booted_rooted {parent next : Nat} {image : Image} :
    Rooted name (started parent ((image.binding parent name).getD next) (next + 1) image).disk :=
  started_may fun inode is => by
    have is : image.binding parent name = some inode := is
    exact ⟨show inode = (image.binding parent name).getD next by rw [is]; rfl, is⟩

theorem rooted_lost {image : Image} {next : Nat} (rooted : Rooted name p)
    (crash : CrashImage p image) : Rooted name (started p.parent p.root next image).disk :=
  started_may fun _ is => ⟨(rooted.crash crash is).1, is⟩

/-- A name that is free now was never taken. -/
theorem Rooted.free (rooted : Rooted name p) (free : p.live.binding p.parent name = none)
    {among : Nat → Prop} : May p p.parent name among :=
  May.wider rooted fun _ is => by rw [free] at is; cases is.2

theorem Rooted.unborn (rooted : Rooted name p) (free : p.live.binding p.parent name = none) :
    Unborn name p := rooted.free free

private theorem bound_rooted {directory : Nat} {label : String} {to : Option Nat}
    (away : directory ≠ p.parent) (rooted : Rooted name p) :
    Rooted name (bound p directory label to) := by
  have same : (bound p directory label to).live.binding p.parent name =
      p.live.binding p.parent name := by
    rw [bound_live, binding_replace, ite_eq_right fun h => away h.1.symm]
  exact May.wider (bound_may (parent := directory) (label := label) (to := to) rooted
    (.inl fun h => away h.1.symm)) fun _ is => ⟨is.1, same.trans is.2⟩

private theorem made_rooted {folder : Inode} {label : String} {kind : FvapiSpec.Store.NodeKind}
    (away : folder.id ≠ k.disk.parent) (rooted : Rooted name k.disk) :
    Rooted name (made k folder label kind).disk := by
  have : Rooted name (created k.disk ⟨k.next, folder.device, kind, []⟩) := created_may rooted
  have := bound_rooted (p := created k.disk ⟨k.next, folder.device, kind, []⟩)
    (directory := folder.id) (label := label) (to := some k.next) away this
  unfold made
  dsimp only
  rw [ite_eq_right away]
  exact this

theorem change_rooted (whole : Whole k.disk k.next) (proper : Proper name k call)
    (change : Change k call p) (rooted : Rooted name k.disk) : Rooted name p := by
  have inner : ∀ {directory : Nat} {folder : Inode}, Inner k directory →
      k.folder directory = some folder → folder.id ≠ k.disk.parent := by
    rintro directory folder ⟨_, _, is, _, away, _⟩ found
    exact Option.some.inj (is.symm.trans found) ▸ away
  have top : ∀ {directory : Nat} {folder : Inode}, Top k directory →
      k.folder directory = some folder → folder.id ≠ k.disk.parent := by
    rintro directory folder ⟨_, is, _, away⟩ found
    exact Option.some.inj (is.symm.trans found) ▸ away
  cases change with
  | none => exact rooted
  | @makeDirectory directory label folder found free =>
    rcases proper with ⟨⟨above, is, here⟩, rfl, _⟩ | ⟨below, _⟩
    · obtain rfl := Option.some.inj (is.symm.trans found)
      have founded := made_founded (name := label) whole
        (folder_some found).1 here
      have : May (made k above label .directory).disk k.disk.parent label (· = k.next) :=
        made_may (rooted.free (here ▸ free)) (.inr rfl)
      rw [Rooted, founded.above]
      exact this.wider fun _ is => ⟨is.trans founded.own.symm, by rw [is]; exact founded.named⟩
    · exact made_rooted (inner below found) rooted
  | createFile found _ =>
    exact made_rooted (proper.elim (fun h => top h.1 found) fun h => inner h.1 found) rooted
  | renameNew found _ _ =>
    exact bound_rooted (inner proper.1 found) (bound_rooted (inner proper.1 found) rooted)
  | link found _ _ => exact bound_rooted (inner proper.1 found) rooted
  | unlink found => exact bound_rooted (inner proper.1 found) rooted
  | replace found _ =>
    exact bound_rooted (top proper.1 found) (bound_rooted (top proper.1 found) rooted)
  | write _ _ _ => exact rewritten_may rooted
  | @sync file node _ _ =>
    have same : (barrier k.disk node).parent = k.disk.parent ∧
        (barrier k.disk node).root = k.disk.root := by unfold barrier; split <;> exact ⟨rfl, rfl⟩
    rw [Rooted, same.1, same.2, barrier_live]
    exact barrier_may rooted

end Rooted

/-! A disk without anything unfinished. -/

/-- Nothing waits for a barrier. -/
structure Still (p : Disk) : Prop where
  file : ∀ node, p.live.inode node.id = some node →
    (⟨node.id, some node, []⟩ : FileWindow) ∈ p.files
  names : ∀ window ∈ p.directories, window.pending = []

section Still

variable {k next : Kernel} {call : Call} {p : Disk}

theorem started_still {parent root next : Nat} {image : Image} :
    Still (started parent root next image).disk where
  file _ there := (started_safe (parent := parent) (root := root) (next := next) there).window
  names window inside := by obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; rfl

theorem Still.safe (still : Still p) {node : Inode} (live : p.live.inode node.id = some node) :
    Safe p node := ⟨live, still.file node live⟩

theorem Still.stays (still : Still p) {next : Nat} (whole : Whole p next) (latest : Latest p)
    {node : Inode} (live : p.live.inode node.id = some node) (kind : node.kind = .directory)
    {name : String} {inode : Nat} {among : Nat → Prop}
    (is : p.live.binding node.id name = some inode) (good : among inode) :
    Stays p node.id name among :=
  latest.stays (whole.directory node (inode_some live).1 kind)
    (fun window inside _ => still.names window inside) is good

/-- A call that changes no name + no byte: at most a barrier. -/
theorem quiet_change (quiet : changes call = false) (change : Change k call p) :
    p = k.disk ∨ ∃ file node, call = .sync file ∧ k.node file = some node ∧
      p = barrier k.disk node := by
  cases change with
  | none => exact .inl rfl
  | sync found _ => exact .inr ⟨_, _, rfl, found, rfl⟩
  | _ => cases quiet

theorem quiet_live (quiet : changes call = false) (change : Change k call p) :
    p.live = k.disk.live := by
  rcases quiet_change quiet change with rfl | ⟨_, _, _, _, rfl⟩
  · rfl
  · exact barrier_live _ _

theorem quiet_still (quiet : changes call = false) (change : Change k call p)
    (still : Still k.disk) : Still p := by
  rcases quiet_change quiet change with rfl | ⟨_, node, _, found, rfl⟩
  · exact still
  · refine ⟨fun other live => ?_, fun window inside => ?_⟩
    · rw [barrier_live] at live
      exact (barrier_safe (node_live found) (still.safe live)).window
    · unfold barrier at inside
      split at inside
      · rcases List.mem_append.mp inside with old | new
        · exact still.names window (List.mem_filter.mp old).1
        · obtain rfl := List.mem_singleton.mp new
          rfl
      · exact still.names window inside

end Still

end FvapiProof.Store.CrashStill
