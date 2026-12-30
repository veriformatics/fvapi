import FvapiProof.Store.CrashDisk
import FvapiSpec.StoreConduct

/-! U4B, B5: what one libc call of the store may do to the disk + to the process's descriptors, by
its answer (`FvapiSpec.StoreNative.after`). `Change` = every way a call may leave the disk, whatever
it answers. A `Careful` call keeps each lasting name + what lies under it: `after_stays`,
`after_safe`, `after_binding`, `after_directory`. -/
namespace FvapiProof.Store.CrashCalls

open FvapiSpec.Store FvapiSpec.StoreNative FvapiProof.Store.NativeKernel
  FvapiProof.Store.CrashDisk

/-- What a call may do to the disk, whatever it answers. -/
inductive Change (k : Kernel) : Call → Persistence → Prop
  | none {call : Call} : Change k call k.disk
  | makeDirectory {directory : Nat} {name : String} {folder : Inode} :
      k.folder directory = some folder → k.disk.live.binding folder.id name = .none →
      Change k (.makeDirectory directory name) (made k folder name .directory).disk
  | createFile {directory : Nat} {name : String} {folder : Inode} :
      k.folder directory = some folder → k.disk.live.binding folder.id name = .none →
      Change k (.createFile directory name) (made k folder name .regular).disk
  | renameNew {directory inode : Nat} {source target : String} {folder : Inode} :
      k.folder directory = some folder → k.disk.live.binding folder.id source = some inode →
      k.disk.live.binding folder.id target = .none →
      Change k (.renameNew directory source target) (moved k.disk folder.id source target inode)
  | link {directory inode : Nat} {source target : String} {folder : Inode} :
      k.folder directory = some folder → k.disk.live.binding folder.id source = some inode →
      k.disk.live.binding folder.id target = .none →
      Change k (.link directory source target) (bound k.disk folder.id target (some inode))
  | unlink {directory : Nat} {name : String} {folder : Inode} :
      k.folder directory = some folder →
      Change k (.unlink directory name) (bound k.disk folder.id name .none)
  | replace {directory inode : Nat} {source target : String} {folder : Inode} :
      k.folder directory = some folder → k.disk.live.binding folder.id source = some inode →
      Change k (.replace directory source target) (moved k.disk folder.id source target inode)
  | write {file count : Nat} {bytes : Bytes} {held : Descriptor} {node : Inode} :
      k.descriptor file = some held → k.node file = some node → node.kind = .regular →
      Change k (.write file bytes) (rewritten k.disk { node with
        bytes := node.bytes.take held.position ++ bytes.take count ++
          node.bytes.drop (held.position + (bytes.take count).length) })
  | sync {file : Nat} {node : Inode} : k.node file = some node → k.honest = true →
      Change k (.sync file) (barrier k.disk node)

section Changes

variable {k next : Kernel} {call : Call} {answer : Reply}

theorem renamed_change (changed : renamed k call = some next) :
    Change k call next.disk := by
  cases call with
  | makeDirectory directory name =>
    simp only [renamed, Option.bind_eq_bind, Option.bind_eq_some_iff] at changed
    obtain ⟨folder, found, rest⟩ := changed
    split at rest
    · cases rest
    · next free =>
      cases rest
      exact .makeDirectory found (by simpa using free)
  | createFile directory name =>
    simp only [renamed, Option.bind_eq_bind, Option.bind_eq_some_iff] at changed
    obtain ⟨folder, found, rest⟩ := changed
    split at rest
    · cases rest
    · next free =>
      cases rest
      exact .createFile found (by simpa using free)
  | renameNew directory source target =>
    simp only [renamed, Option.bind_eq_bind, Option.bind_eq_some_iff] at changed
    obtain ⟨folder, found, inode, is, rest⟩ := changed
    split at rest
    · cases rest
    · next free =>
      cases rest
      exact .renameNew found is (by simpa using free)
  | link directory source target =>
    simp only [renamed, Option.bind_eq_bind, Option.bind_eq_some_iff] at changed
    obtain ⟨folder, found, inode, is, rest⟩ := changed
    split at rest
    · cases rest
    · next free =>
      cases rest
      exact .link found is (by simpa using free)
  | unlink directory name =>
    simp only [renamed, Option.bind_eq_bind, Option.bind_eq_some_iff] at changed
    obtain ⟨folder, found, _, _, rest⟩ := changed
    cases rest
    exact .unlink found
  | replace directory source target =>
    simp only [renamed, Option.bind_eq_bind, Option.bind_eq_some_iff] at changed
    obtain ⟨folder, found, inode, is, rest⟩ := changed
    split at rest
    · cases rest; exact .none
    · cases rest; exact .replace found is
  | _ => cases changed

private theorem put_change {file count : Nat} {bytes : Bytes} {honest : Bool}
    (done : put { k with honest } file (bytes.take count) = some next) :
    Change k (.write file bytes) next.disk := by
  unfold put at done
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at done
  obtain ⟨held, there, node, found, rest⟩ := done
  split at rest
  · cases rest
  · next regular =>
    cases rest
    exact .write there found (by simpa using regular)

private theorem opened_same {file inode : Nat} (inside : next ∈ opened k file inode) :
    next.disk = k.disk := (opened_did inside).1

/-- Every answer leaves the disk as it was or changed in the call's one way. -/
theorem after_change (inside : next ∈ after k call answer) : Change k call next.disk := by
  have same : ∀ {n : Kernel}, n.disk = k.disk → Change k call n.disk := by
    intro n disk
    rw [disk]
    exact .none
  unfold after at inside
  split at inside
  · cases inside
  · split at inside
    · cases inside
    · rw [List.mem_singleton.mp inside]; exact same rfl
  · split at inside
    · cases inside
    · rw [List.mem_singleton.mp inside]; exact same rfl
  · rw [List.mem_singleton.mp inside]; exact same rfl
  · rcases List.mem_cons.mp inside with rfl | some'
    · exact same rfl
    · obtain ⟨_, _, done⟩ := List.mem_filterMap.mp some'
      exact put_change done
  · rcases List.mem_cons.mp inside with rfl | changed
    · exact same rfl
    · exact renamed_change (Option.mem_toList.mp changed)
  · exact same (opened_same inside)
  · split at inside
    · split at inside
      · exact same (opened_same inside)
      · cases inside
    · cases inside
  · split at inside
    · next made found =>
      rw [opened_same inside]
      exact renamed_change found
    · cases inside
  · exact renamed_change (Option.mem_toList.mp inside)
  · exact renamed_change (Option.mem_toList.mp inside)
  · exact renamed_change (Option.mem_toList.mp inside)
  · exact renamed_change (Option.mem_toList.mp inside)
  · exact renamed_change (Option.mem_toList.mp inside)
  · split at inside
    · split at inside
      · rw [List.mem_singleton.mp inside]; exact same rfl
      · cases inside
    · cases inside
  · split at inside
    · split at inside
      · rw [List.mem_singleton.mp inside]; exact same rfl
      · cases inside
    · cases inside
  · split at inside
    · cases inside
    · split at inside
      · rw [List.mem_singleton.mp inside]; exact same rfl
      · obtain ⟨_, done, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
        have := put_change (honest := k.honest) done
        exact this
  · split at inside
    · next node found =>
      rw [List.mem_singleton.mp inside]
      split
      · next honest => exact .sync found honest
      · exact same rfl
    · cases inside
  · split at inside
    · cases inside
    · rw [List.mem_singleton.mp inside]; exact same rfl
  · split at inside
    · rw [List.mem_singleton.mp inside]; exact same rfl
    · cases inside
  · cases inside

end Changes

export FvapiSpec.StoreNative (Temporary)

/-- No name but temporary ones leads to the file. -/
def Loose (p : Persistence) (inode : Nat) : Prop :=
  ∀ directory name, p.live.binding directory name = some inode → Temporary name

/-- No barrier has covered the file yet. -/
def Raw (p : Persistence) (inode : Nat) : Prop :=
  ∀ window ∈ p.files, window.inode = inode → window.stable = none

/-- The directory is not the trusted one that holds the store. -/
def Below (k : Kernel) (directory : Nat) : Prop :=
  ∀ folder, k.folder directory = some folder → folder.id ≠ k.disk.parent

/-- A call that takes nothing lasting from a disk: it unlinks + renames temporary names alone,
writes to files without another name that no barrier has covered, and lets CURRENT, the store's root
+ the names beside it be. -/
def Careful (k : Kernel) : Call → Prop
  | .makeDirectory directory name | .createFile directory name =>
      name ≠ "CURRENT" ∧ Below k directory
  | .write file _ => ∀ node, k.node file = some node →
      Loose k.disk node.id ∧ Raw k.disk node.id
  | .unlink directory name => Temporary name ∧ Below k directory
  | .renameNew directory source target | .link directory source target =>
      Temporary source ∧ target ≠ "CURRENT" ∧ Below k directory
  | .replace _ _ _ => False
  | _ => True

section Keeps

variable {k next : Kernel} {call : Call} {answer : Reply} {p : Persistence}
  {directory : Nat} {name : String}

theorem change_stays {among : Nat → Prop} (whole : Whole k.disk k.next) (careful : Careful k call)
    (lasting : ¬ Temporary name ∨ directory = k.disk.parent) (change : Change k call p)
    (stays : Stays k.disk directory name among) : Stays p directory name among := by
  have unbound : ∀ {parent : Nat} {label : String}, k.disk.live.binding parent label = none →
      ¬ (directory = parent ∧ name = label) := by
    rintro parent label free ⟨rfl, rfl⟩
    obtain ⟨inode, is, _⟩ := stays.live
    rw [free] at is
    cases is
  have made' : ∀ {folder : Inode} {label : String} {kind : NodeKind},
      k.disk.live.binding folder.id label = none →
      Stays (made k folder label kind).disk directory name among := by
    intro folder label kind free
    have := bound_stays (parent := folder.id) (label := label) (to := some k.next)
      (created_stays (node := ⟨k.next, folder.device, kind, []⟩) whole rfl stays)
      (.inl (unbound free))
    unfold made
    dsimp only
    split
    · exact ⟨this.live, this.window, this.all⟩
    · exact this
  cases change with
  | none => exact stays
  | makeDirectory _ free => exact made' free
  | createFile _ free => exact made' free
  | renameNew found _ free =>
    exact bound_stays (bound_stays stays (.inl (unbound free))) (.inl fun same => lasting.elim
      (fun lasting => lasting (same.2 ▸ careful.1)) fun here => careful.2.2 _ found (same.1 ▸ here))
  | link _ _ free => exact bound_stays stays (.inl (unbound free))
  | unlink found =>
    exact bound_stays stays (.inl fun same => lasting.elim
      (fun lasting => lasting (same.2 ▸ careful.1)) fun here => careful.2 _ found (same.1 ▸ here))
  | replace _ _ => exact careful.elim
  | write _ _ _ => exact rewritten_stays stays
  | sync _ _ => exact barrier_stays stays

/-- Nothing is put under CURRENT's name or beside the store. -/
theorem change_may {among : Nat → Prop} (careful : Careful k call)
    (apart : name = "CURRENT" ∨ directory = k.disk.parent) (change : Change k call p)
    (may : May k.disk directory name among) : May p directory name among := by
  have other : ∀ {parent : Nat} {label : String}, label ≠ "CURRENT" → parent ≠ k.disk.parent →
      ¬ (directory = parent ∧ name = label) := by
    rintro parent label plain below ⟨rfl, rfl⟩
    exact apart.elim plain below
  have made' : ∀ {folder : Inode} {label : String} {kind : NodeKind},
      label ≠ "CURRENT" → folder.id ≠ k.disk.parent →
      May (made k folder label kind).disk directory name among := by
    intro folder label kind plain below
    have := bound_may (parent := folder.id) (label := label) (to := some k.next)
      (created_may (node := ⟨k.next, folder.device, kind, []⟩) may) (.inl (other plain below))
    unfold made
    dsimp only
    split
    · exact ⟨this.live, this.all⟩
    · exact this
  cases change with
  | none => exact may
  | makeDirectory found _ => exact made' careful.1 (careful.2 _ found)
  | createFile found _ => exact made' careful.1 (careful.2 _ found)
  | renameNew found _ _ =>
    exact bound_may (bound_may may (.inl (other careful.2.1 (careful.2.2 _ found)))) (.inr nofun)
  | link found _ _ => exact bound_may may (.inl (other careful.2.1 (careful.2.2 _ found)))
  | unlink _ => exact bound_may may (.inr nofun)
  | replace _ _ => exact careful.elim
  | write _ _ _ => exact rewritten_may may
  | sync _ _ => exact barrier_may may

theorem change_safe {node : Inode} (whole : Whole k.disk k.next) (careful : Careful k call)
    (change : Change k call p) (safe : Safe k.disk node) : Safe p node := by
  have made' : ∀ {folder : Inode} {label : String} {kind : NodeKind},
      Safe (made k folder label kind).disk node := by
    intro folder label kind
    have := bound_safe (parent := folder.id) (label := label) (to := some k.next)
      (created_safe (node := ⟨k.next, folder.device, kind, []⟩) whole rfl safe)
    unfold made
    dsimp only
    split
    · exact ⟨this.live, this.window⟩
    · exact this
  cases change with
  | none => exact safe
  | makeDirectory _ _ => exact made'
  | createFile _ _ => exact made'
  | renameNew _ _ _ => exact bound_safe (bound_safe safe)
  | link _ _ _ => exact bound_safe safe
  | unlink _ => exact bound_safe safe
  | replace _ _ => exact bound_safe (bound_safe safe)
  | @write file count bytes held old there found regular =>
    refine rewritten_safe safe fun same => ?_
    have := (careful _ found).2 _ safe.window same
    cases this
  | sync found _ => exact barrier_safe (node_live found) safe

/-- A lasting name leads where it led. -/
theorem change_binding {inode : Nat} (careful : Careful k call)
    (lasting : ¬ Temporary name ∨ directory = k.disk.parent) (change : Change k call p)
    (is : k.disk.live.binding directory name = some inode) :
    p.live.binding directory name = some inode := by
  have unbound : ∀ {parent : Nat} {label : String}, k.disk.live.binding parent label = none →
      ¬ (directory = parent ∧ name = label) := by
    rintro parent label free ⟨rfl, rfl⟩
    rw [free] at is
    cases is
  have made' : ∀ {folder : Inode} {label : String} {kind : NodeKind},
      k.disk.live.binding folder.id label = none →
      (made k folder label kind).disk.live.binding directory name = some inode := by
    intro folder label kind free
    have : (made k folder label kind).disk.live =
        replaceBinding (replaceInode k.disk.live ⟨k.next, folder.device, kind, []⟩) folder.id label
          (some k.next) := by
      unfold made; dsimp only; split <;> rfl
    rw [this, binding_replace, ite_eq_right (unbound free)]
    exact is
  cases change with
  | none => exact is
  | makeDirectory _ free => exact made' free
  | createFile _ free => exact made' free
  | renameNew found _ free =>
    unfold moved
    rw [bound_live, binding_replace, ite_eq_right fun same : directory = _ ∧ name = _ =>
      lasting.elim
        (fun lasting => lasting (same.2 ▸ careful.1))
        fun here => careful.2.2 _ found (same.1.symm.trans here),
      bound_live, binding_replace, ite_eq_right (unbound free)]
    exact is
  | link _ _ free =>
    rw [bound_live, binding_replace, ite_eq_right (unbound free)]
    exact is
  | unlink found =>
    rw [bound_live, binding_replace, ite_eq_right fun same : directory = _ ∧ name = _ =>
      lasting.elim
        (fun lasting => lasting (same.2 ▸ careful.1))
        fun here => careful.2 _ found (same.1.symm.trans here)]
    exact is
  | replace _ _ => exact careful.elim
  | write _ _ _ => exact is
  | sync _ _ => rw [barrier_live]; exact is

/-- A live node stays what it is, but for a file without a lasting name. -/
theorem change_node {node : Inode} (whole : Whole k.disk k.next) (careful : Careful k call)
    (firm : node.kind = .directory ∨ ¬ Loose k.disk node.id) (change : Change k call p)
    (live : k.disk.live.inode node.id = some node) : p.live.inode node.id = some node := by
  have made' : ∀ {folder : Inode} {label : String} {kind : NodeKind},
      (made k folder label kind).disk.live.inode node.id = some node := by
    intro folder label kind
    have : (made k folder label kind).disk.live =
        replaceBinding (replaceInode k.disk.live ⟨k.next, folder.device, kind, []⟩) folder.id label
          (some k.next) := by
      unfold made; dsimp only; split <;> rfl
    rw [this]
    refine (inode_replace _ _ _).trans ?_
    have := whole.inodes _ (inode_some live).1
    rw [ite_eq_right (by dsimp only; omega)]
    exact live
  cases change with
  | none => exact live
  | makeDirectory _ _ => exact made'
  | createFile _ _ => exact made'
  | renameNew _ _ _ => exact live
  | link _ _ _ => exact live
  | unlink _ => exact live
  | replace _ _ => exact live
  | @write file count bytes held old there found regular =>
    refine (inode_replace _ _ _).trans ?_
    rw [ite_eq_right]
    · exact live
    · intro same
      have same : node.id = old.id := same
      rcases firm with directory | firm
      · rw [same, node_live found] at live
        rw [Option.some.inj live, directory] at regular
        cases regular
      · exact firm (same ▸ (careful _ found).1)
  | sync _ _ => rw [barrier_live]; exact live

/-- The store's root + its parent stay the directories they are. -/
theorem change_root (careful : Careful k call) (change : Change k call p) :
    p.root = k.disk.root ∧ p.parent = k.disk.parent := by
  have made' : ∀ {folder : Inode} {label : String} {kind : NodeKind}, folder.id ≠ k.disk.parent →
      (made k folder label kind).disk.root = k.disk.root ∧
        (made k folder label kind).disk.parent = k.disk.parent := by
    intro folder label kind other
    unfold made
    dsimp only
    rw [ite_eq_right other]
    exact ⟨rfl, rfl⟩
  cases change with
  | makeDirectory found _ => exact made' (careful.2 _ found)
  | createFile found _ => exact made' (careful.2 _ found)
  | sync _ _ => unfold barrier; split <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

end Keeps

/-- What careful calls keep, whatever they answer. -/
def Kept (holds : Persistence → Prop) : Prop :=
  ∀ {k next : Kernel} {call : Call} {answer : Reply}, Whole k.disk k.next → Careful k call →
    next ∈ after k call answer → holds k.disk → holds next.disk

section Closed

variable {directory inode : Nat} {name : String}

theorem kept_and {first rest : Persistence → Prop} (one : Kept first) (two : Kept rest) :
    Kept fun p => first p ∧ rest p :=
  fun whole careful inside held =>
    ⟨one whole careful inside held.1, two whole careful inside held.2⟩

theorem kept_all {α : Type} {holds : α → Persistence → Prop} (each : ∀ a, Kept (holds a)) :
    Kept fun p => ∀ a, holds a p :=
  fun whole careful inside held a => each a whole careful inside (held a)

theorem kept_exists {α : Type} {holds : α → Persistence → Prop} (each : ∀ a, Kept (holds a)) :
    Kept fun p => ∃ a, holds a p :=
  fun whole careful inside ⟨a, held⟩ => ⟨a, each a whole careful inside held⟩

theorem kept_const (p : Prop) : Kept fun _ => p := fun _ _ _ held => held

theorem kept_stays {among : Nat → Prop} (lasting : ¬ Temporary name) :
    Kept fun p => Stays p directory name among :=
  fun whole careful inside held =>
    change_stays whole careful (.inl lasting) (after_change inside) held

theorem kept_binding (lasting : ¬ Temporary name) :
    Kept fun p => p.live.binding directory name = some inode :=
  fun _ careful inside held => change_binding careful (.inl lasting) (after_change inside) held

/-- The names beside the store are left alone, whatever they are. -/
theorem kept_beside {parent : Nat} {among : Nat → Prop} :
    Kept fun p => p.parent = parent ∧ p.live.binding parent name = some inode ∧
      Stays p parent name among := by
  rintro k next call answer whole careful inside ⟨rfl, is, stays⟩
  exact ⟨(change_root careful (after_change inside)).2,
    change_binding careful (.inr rfl) (after_change inside) is,
    change_stays whole careful (.inr rfl) (after_change inside) stays⟩

/-- CURRENT leads nowhere but where it might have led before. -/
theorem kept_current {among : Nat → Prop} : Kept fun p => May p directory "CURRENT" among :=
  fun _ careful inside held => change_may careful (.inl rfl) (after_change inside) held

/-- No name beside the store leads where it did not. -/
theorem kept_around {parent : Nat} {among : Nat → Prop} :
    Kept fun p => p.parent = parent ∧ May p parent name among := by
  rintro k next call answer whole careful inside ⟨rfl, may⟩
  exact ⟨(change_root careful (after_change inside)).2,
    change_may careful (.inr rfl) (after_change inside) may⟩

/-- A file that a lasting name leads to, or a directory. -/
def Firm (p : Persistence) (node : Inode) : Prop :=
  node.kind = .directory ∨ ∃ directory name, ¬ Temporary name ∧
    p.live.binding directory name = some node.id

theorem Firm.tight {p : Persistence} {node : Inode} (firm : Firm p node) :
    node.kind = .directory ∨ ¬ Loose p node.id :=
  firm.imp_right fun ⟨directory, name, lasting, is⟩ loose => lasting (loose directory name is)

theorem kept_firm {node : Inode} : Kept fun p => Firm p node := by
  intro k next call answer whole careful inside firm
  refine firm.imp_right fun ⟨directory, name, lasting, is⟩ => ⟨directory, name, lasting, ?_⟩
  exact change_binding careful (.inl lasting) (after_change inside) is

/-- What a barrier covered stays, a name or none. -/
theorem kept_safe {node : Inode} : Kept fun p => Safe p node :=
  fun whole careful inside held => change_safe whole careful (after_change inside) held

theorem kept_node {node : Inode} : Kept fun p => Firm p node ∧ p.live.inode node.id = some node :=
  fun whole careful inside held => ⟨kept_firm whole careful inside held.1,
    change_node whole careful held.1.tight (after_change inside) held.2⟩

theorem kept_root (root parent : Nat) : Kept fun p => p.root = root ∧ p.parent = parent :=
  fun _ careful inside held =>
    have same := change_root careful (after_change inside)
    ⟨same.1.trans held.1, same.2.trans held.2⟩

/-- No call takes a node from a live disk. -/
theorem change_live {k : Kernel} {call : Call} {p : Persistence} {id : Nat}
    (change : Change k call p)
    (live : (k.disk.live.inode id).isSome = true) :
    (p.live.inode id).isSome = true ∧ p.parent = k.disk.parent := by
  have put : ∀ node : Inode, ((replaceInode k.disk.live node).inode id).isSome = true := by
    intro node
    rw [inode_replace]
    split
    · rfl
    · exact live
  have made' : ∀ {folder : Inode} {name : String} {kind : NodeKind},
      ((made k folder name kind).disk.live.inode id).isSome = true ∧
        (made k folder name kind).disk.parent = k.disk.parent := by
    intro folder name kind
    unfold made
    dsimp only
    split <;> exact ⟨put _, rfl⟩
  cases change with
  | none => exact ⟨live, rfl⟩
  | makeDirectory _ _ => exact made'
  | createFile _ _ => exact made'
  | renameNew _ _ _ => exact ⟨live, rfl⟩
  | link _ _ _ => exact ⟨live, rfl⟩
  | unlink _ => exact ⟨live, rfl⟩
  | replace _ _ => exact ⟨live, rfl⟩
  | write _ _ _ => exact ⟨put _, rfl⟩
  | sync _ _ =>
    rw [barrier_live]
    refine ⟨live, ?_⟩
    unfold barrier
    split <;> rfl

end Closed

end FvapiProof.Store.CrashCalls
