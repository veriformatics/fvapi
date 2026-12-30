import FvapiProof.Store.NativeKernel

/-! U4B, B5: what a disk keeps through a power loss while the store works on it (contract
`docs/contracts/U4B-native.md` § 4, O2 + O3). `Stays`: a name leads to the same inode in every
version of its directory that a power loss may pick; `May`: so it does where it leads anywhere;
`Safe`: a node's last barrier covers what it is now. A `Careful` call (it unlinks + renames
temporary names alone, writes to files no other name leads to) takes neither away, whatever it
answers: `after_stays`, `after_safe`. -/
namespace FvapiProof.Store.CrashDisk

open FvapiSpec.Store FvapiSpec.StoreNative FvapiProof.Store.NativeKernel

section Images

variable {image : Image}

theorem inode_replace (image : Image) (node : Inode) (id : Nat) :
    (replaceInode image node).inode id = if id = node.id then some node else image.inode id := by
  unfold replaceInode Image.inode
  rw [List.find?_append]
  by_cases same : id = node.id
  · subst same
    rw [ite_eq_left rfl, List.find?_eq_none.mpr fun other inside => by
      have := (List.mem_filter.mp inside).2
      simp only [bne_iff_ne, ne_eq] at this
      simpa using this]
    simp
  · rw [ite_eq_right same]
    have other : [node].find? (fun n => n.id == id) = none := by
      simp [show ¬ node.id = id from fun h => same h.symm]
    rw [other, Option.or_none, List.find?_filter]
    refine find_congr fun n _ => ?_
    by_cases here : n.id = id
    · simp [here, same]
    · simp [here]

theorem binding_replace (image : Image) (directory : Nat) (name : String) (to : Option Nat)
    (parent : Nat) (wanted : String) :
    (replaceBinding image directory name to).binding parent wanted =
      if parent = directory ∧ wanted = name then to else image.binding parent wanted := by
  unfold replaceBinding Image.binding
  rw [List.find?_append]
  by_cases same : parent = directory ∧ wanted = name
  · obtain ⟨rfl, rfl⟩ := same
    rw [ite_eq_left ⟨rfl, rfl⟩, List.find?_eq_none.mpr fun other inside => by
      have := (List.mem_filter.mp inside).2
      simpa only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_true] using this]
    cases to <;> simp
  · rw [ite_eq_right same]
    have other : (to.toList.map fun id => (⟨directory, name, id⟩ : Binding)).find?
        (fun b => b.parent == parent && b.name == wanted) = none := by
      refine List.find?_eq_none.mpr fun b inside => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact fun h => same ⟨h.1.symm, h.2.symm⟩
    rw [other, Option.or_none, List.find?_filter]
    congr 1
    refine find_congr fun b _ => ?_
    by_cases here : b.parent = parent ∧ b.name = wanted
    · obtain ⟨rfl, rfl⟩ := here
      have : (b.parent == directory && b.name == name) = false := by
        simp only [Bool.and_eq_false_imp, beq_iff_eq, beq_eq_false_iff_ne, ne_eq]
        exact fun h h' => same ⟨h, h'⟩
      simp [this]
    · have : (b.parent == parent && b.name == wanted) = false := by
        simp only [Bool.and_eq_false_imp, beq_iff_eq, beq_eq_false_iff_ne, ne_eq]
        exact fun h h' => here ⟨h, h'⟩
      simp [this]

/-- The inode that one version of a directory gives a name. -/
def within (version : List Binding) (name : String) : Option Nat :=
  (version.find? fun binding => binding.name == name).map Binding.inode

theorem within_live (image : Image) (directory : Nat) (name : String) :
    within (image.bindings.filter fun binding => binding.parent == directory) name =
      image.binding directory name := by
  unfold within Image.binding
  rw [List.find?_filter]
  congr 1

end Images

/-- Whatever version of the directory a power loss picks, `name` leads to one of `among`. -/
structure Stays (p : Persistence) (directory : Nat) (name : String) (among : Nat → Prop) :
    Prop where
  live : ∃ inode, p.live.binding directory name = some inode ∧ among inode
  window : ∃ window ∈ p.directories, window.directory = directory
  all : ∀ window ∈ p.directories, window.directory = directory →
    ∀ version ∈ window.stable :: window.pending,
      ∃ inode, within version name = some inode ∧ among inode

/-- Whatever version of the directory a power loss picks, `name` leads to one of `among`, where it
leads anywhere. -/
structure May (p : Persistence) (directory : Nat) (name : String) (among : Nat → Prop) :
    Prop where
  live : ∀ inode, p.live.binding directory name = some inode → among inode
  all : ∀ window ∈ p.directories, window.directory = directory →
    ∀ version ∈ window.stable :: window.pending, ∀ inode, within version name = some inode →
      among inode

/-- What the node is now is on the disk. -/
structure Safe (p : Persistence) (node : Inode) : Prop where
  live : p.live.inode node.id = some node
  window : ⟨node.id, some node, []⟩ ∈ p.files

section Crash

variable {p : Persistence} {image : Image} {directory : Nat} {name : String} {among : Nat → Prop}

theorem Stays.crash (stays : Stays p directory name among) (crash : CrashImage p image) :
    ∃ inode, image.binding directory name = some inode ∧ among inode := by
  obtain ⟨window, inside, here⟩ := stays.window
  obtain ⟨version, picked, same⟩ := crash.2.2.1 window inside name
  obtain ⟨inode, there, good⟩ := stays.all window inside here version picked
  exact ⟨inode, by rw [← here, same]; exact there, good⟩

/-- A binding by its parent + name. -/
theorem binding_from {parent id : Nat} {label : String}
    (found : image.binding parent label = some id) :
    ∃ binding ∈ image.bindings, binding.parent = parent := by
  unfold Image.binding at found
  obtain ⟨binding, there, _⟩ := Option.map_eq_some_iff.mp found
  have own := List.find?_some there
  simp only [Bool.and_eq_true, beq_iff_eq] at own
  exact ⟨binding, List.mem_of_find?_eq_some there, own.1⟩

theorem May.crash (may : May p directory name among) (crash : CrashImage p image) {inode : Nat}
    (is : image.binding directory name = some inode) : among inode := by
  obtain ⟨binding, there, own⟩ := binding_from is
  obtain ⟨window, inside, here⟩ := crash.2.2.2.1 binding there
  have here := here.trans own
  obtain ⟨version, picked, same⟩ := crash.2.2.1 window inside name
  rw [here, is] at same
  exact may.all window inside here version picked inode same.symm

theorem May.wider {more : Nat → Prop} (may : May p directory name among)
    (wider : ∀ inode, among inode → more inode) : May p directory name more where
  live inode is := wider inode (may.live inode is)
  all window inside here version picked inode is :=
    wider inode (may.all window inside here version picked inode is)

theorem Stays.may (stays : Stays p directory name among) : May p directory name among where
  live inode is := by
    obtain ⟨other, there, good⟩ := stays.live
    rw [is] at there
    exact Option.some.inj there ▸ good
  all window inside here version picked inode is := by
    obtain ⟨other, there, good⟩ := stays.all window inside here version picked
    rw [is] at there
    exact Option.some.inj there ▸ good

theorem Safe.crash {node : Inode} (safe : Safe p node) (crash : CrashImage p image) :
    image.inode node.id = some node := by
  have := crash.1 _ safe.window
  unfold FileCrashChoice at this
  rwa [ite_eq_left rfl] at this

theorem Stays.wider {more : Nat → Prop} (stays : Stays p directory name among)
    (wider : ∀ inode, among inode → more inode) : Stays p directory name more where
  live := let ⟨inode, is, good⟩ := stays.live; ⟨inode, is, wider inode good⟩
  window := stays.window
  all window inside here version picked :=
    let ⟨inode, is, good⟩ := stays.all window inside here version picked
    ⟨inode, is, wider inode good⟩

end Crash

/-! What each change of a disk keeps + gives. -/

section Changes

variable {p : Persistence} {next directory : Nat} {name : String} {among : Nat → Prop}

theorem bound_live (p : Persistence) (parent : Nat) (label : String) (to : Option Nat) :
    (bound p parent label to).live = replaceBinding p.live parent label to := rfl

theorem bound_stays {parent : Nat} {label : String} {to : Option Nat}
    (stays : Stays p directory name among)
    (kept : ¬ (directory = parent ∧ name = label) ∨ ∃ inode, to = some inode ∧ among inode) :
    Stays (bound p parent label to) directory name among := by
  have now : ∃ inode, (bound p parent label to).live.binding directory name = some inode ∧
      among inode := by
    rw [bound_live, binding_replace]
    split
    · next same =>
      rcases kept with other | here
      · exact absurd same other
      · exact here
    · exact stays.live
  refine ⟨now, ?_, ?_⟩
  · obtain ⟨window, inside, here⟩ := stays.window
    by_cases same : window.directory = parent
    · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨inside, by simpa using same⟩)), here⟩
    · exact ⟨window, List.mem_append_left _ (List.mem_filter.mpr ⟨inside, by simpa using same⟩),
        here⟩
  · intro window inside here version picked
    rcases List.mem_append.mp inside with old | new
    · exact stays.all window (List.mem_filter.mp old).1 here version picked
    · obtain ⟨old, there, rfl⟩ := List.mem_map.mp new
      have there := List.mem_filter.mp there
      have own : old.directory = parent := by simpa using there.2
      rcases List.mem_cons.mp picked with rfl | later
      · exact stays.all old there.1 here _ List.mem_cons_self
      · rcases List.mem_append.mp later with before | last
        · exact stays.all old there.1 here version (List.mem_cons_of_mem _ before)
        · rw [List.mem_singleton.mp last]
          have : within ((replaceBinding p.live parent label to).bindings.filter
              fun binding => binding.parent == parent) name =
              (bound p parent label to).live.binding directory name := by
            rw [within_live, bound_live, ← own, here]
          rw [this]
          exact now

theorem bound_may {parent : Nat} {label : String} {to : Option Nat}
    (may : May p directory name among)
    (kept : ¬ (directory = parent ∧ name = label) ∨ ∀ inode, to = some inode → among inode) :
    May (bound p parent label to) directory name among := by
  have now : ∀ inode, (bound p parent label to).live.binding directory name = some inode →
      among inode := by
    intro inode is
    rw [bound_live, binding_replace] at is
    split at is
    · next same => exact (kept.resolve_left fun other => other same) inode is
    · exact may.live inode is
  refine ⟨now, ?_⟩
  intro window inside here version picked inode is
  rcases List.mem_append.mp inside with old | new
  · exact may.all window (List.mem_filter.mp old).1 here version picked inode is
  · obtain ⟨old, there, rfl⟩ := List.mem_map.mp new
    have there := List.mem_filter.mp there
    have own : old.directory = parent := by simpa using there.2
    rcases List.mem_cons.mp picked with rfl | later
    · exact may.all old there.1 here _ List.mem_cons_self inode is
    · rcases List.mem_append.mp later with before | last
      · exact may.all old there.1 here version (List.mem_cons_of_mem _ before) inode is
      · rw [List.mem_singleton.mp last] at is
        have : within ((replaceBinding p.live parent label to).bindings.filter
            fun binding => binding.parent == parent) name =
            (bound p parent label to).live.binding directory name := by
          rw [within_live, bound_live, ← own, here]
        rw [this] at is
        exact now inode is

theorem bound_safe {parent : Nat} {label : String} {to : Option Nat} {node : Inode}
    (safe : Safe p node) : Safe (bound p parent label to) node := ⟨safe.live, safe.window⟩

theorem created_stays {node : Inode} (whole : Whole p next) (fresh : node.id = next)
    (stays : Stays p directory name among) : Stays (created p node) directory name among := by
  have other : directory ≠ node.id := by
    obtain ⟨window, inside, here⟩ := stays.window
    have := (whole.directories window inside).1
    omega
  refine ⟨stays.live, ?_, ?_⟩
  · obtain ⟨window, inside, here⟩ := stays.window
    exact ⟨window, List.mem_append_left _ inside, here⟩
  · intro window inside here
    rcases List.mem_append.mp inside with old | new
    · exact stays.all window old here
    · split at new
      · rw [List.mem_singleton.mp new] at here
        exact absurd here.symm other
      · cases new

theorem created_may {node : Inode} (may : May p directory name among) :
    May (created p node) directory name among := by
  refine ⟨may.live, ?_⟩
  intro window inside here version picked inode is
  rcases List.mem_append.mp inside with old | new
  · exact may.all window old here version picked inode is
  · split at new
    · rw [List.mem_singleton.mp new] at picked
      rw [List.mem_singleton.mp picked] at is
      cases is
    · cases new

/-- No name is under a number that is still to come. -/
theorem fresh_may (whole : Whole p next) : May p next name among := by
  constructor
  · intro inode is
    obtain ⟨binding, there, own⟩ := binding_from is
    have := whole.owners binding there
    omega
  · intro window inside here
    have := (whole.directories window inside).1
    omega

theorem created_safe {node other : Inode} (whole : Whole p next) (fresh : node.id = next)
    (safe : Safe p other) : Safe (created p node) other := by
  have apart : other.id ≠ node.id := by
    have := whole.inodes _ (inode_some safe.live).1
    omega
  exact ⟨by rw [show (created p node).live = replaceInode p.live node from rfl, inode_replace,
    ite_eq_right apart]; exact safe.live, List.mem_append_left _ safe.window⟩

theorem rewritten_stays {node : Inode} (stays : Stays p directory name among) :
    Stays (rewritten p node) directory name among := ⟨stays.live, stays.window, stays.all⟩

theorem rewritten_may {node : Inode} (may : May p directory name among) :
    May (rewritten p node) directory name among := ⟨may.live, may.all⟩

theorem rewritten_safe {node other : Inode} (safe : Safe p other) (apart : other.id ≠ node.id) :
    Safe (rewritten p node) other :=
  ⟨by rw [show (rewritten p node).live = replaceInode p.live node from rfl, inode_replace,
      ite_eq_right apart]; exact safe.live,
    List.mem_append_left _ (List.mem_filter.mpr ⟨safe.window, by simpa using apart⟩)⟩

theorem barrier_live (p : Persistence) (node : Inode) : (barrier p node).live = p.live := by
  unfold barrier; split <;> rfl

theorem barrier_stays {node : Inode} (stays : Stays p directory name among) :
    Stays (barrier p node) directory name among := by
  unfold barrier
  split
  · refine ⟨stays.live, ?_, ?_⟩
    · obtain ⟨window, inside, here⟩ := stays.window
      by_cases same : window.directory = node.id
      · exact ⟨_, List.mem_append_right _ List.mem_cons_self, same.symm.trans here⟩
      · exact ⟨window, List.mem_append_left _ (List.mem_filter.mpr
          ⟨inside, by simpa using same⟩), here⟩
    · intro window inside here version picked
      rcases List.mem_append.mp inside with old | new
      · exact stays.all window (List.mem_filter.mp old).1 here version picked
      · rw [List.mem_singleton.mp new] at here picked
        rw [List.mem_singleton.mp picked, within_live, show node.id = directory from here]
        exact stays.live
  · exact ⟨stays.live, stays.window, stays.all⟩

theorem barrier_may {node : Inode} (may : May p directory name among) :
    May (barrier p node) directory name among := by
  unfold barrier
  split
  · refine ⟨may.live, ?_⟩
    intro window inside here version picked inode is
    rcases List.mem_append.mp inside with old | new
    · exact may.all window (List.mem_filter.mp old).1 here version picked inode is
    · rw [List.mem_singleton.mp new] at here picked
      rw [List.mem_singleton.mp picked, within_live, show node.id = directory from here] at is
      exact may.live inode is
  · exact ⟨may.live, may.all⟩

/-- A directory's barrier: every name in it stays, as it is now. -/
theorem barrier_name {node : Inode} {inode : Nat} (kind : node.kind = .directory)
    (named : p.live.binding node.id name = some inode) :
    Stays (barrier p node) node.id name (· = inode) := by
  unfold barrier
  rw [ite_eq_left kind]
  refine ⟨⟨inode, named, rfl⟩, ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩, ?_⟩
  intro window inside here version picked
  rcases List.mem_append.mp inside with old | new
  · have := (List.mem_filter.mp old).2
    simp only [bne_iff_ne, ne_eq] at this
    exact absurd here this
  · rw [List.mem_singleton.mp new] at picked
    rw [List.mem_singleton.mp picked, within_live]
    exact ⟨inode, named, rfl⟩

private theorem stabilized (p : Persistence) (directory : Nat) {node : Inode}
    (live : p.live.inode node.id = some node) {window : FileWindow} (inside : window ∈ p.files)
    (here : window.inode = node.id)
    (covered : window = ⟨node.id, some node, []⟩ ∨ node.kind = .directory ∧
      (node.id = directory ∨ ∃ name, p.live.binding directory name = some node.id)) :
    ⟨node.id, some node, []⟩ ∈ stabilizedDirectories p directory := by
  refine List.mem_map.mpr ⟨window, inside, ?_⟩
  simp only [here, live]
  rcases covered with rfl | ⟨kind, reached⟩
  · split <;> rfl
  · have : (node.kind == NodeKind.directory && (node.id == directory ||
        p.live.bindings.any fun binding => binding.parent == directory &&
          binding.inode == node.id)) = true := by
      rw [Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨by simpa using kind, ?_⟩
      rcases reached with same | ⟨name, named⟩
      · exact .inl (by simpa using same)
      · refine .inr (List.any_eq_true.mpr ?_)
        unfold Image.binding at named
        obtain ⟨binding, there, to⟩ := Option.map_eq_some_iff.mp named
        have := List.find?_some there
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact ⟨binding, List.mem_of_find?_eq_some there, by simp [this.1, to]⟩
    rw [ite_eq_left this]

theorem barrier_safe {node other : Inode} (live : p.live.inode node.id = some node)
    (safe : Safe p other) : Safe (barrier p node) other := by
  refine ⟨by rw [barrier_live]; exact safe.live, ?_⟩
  unfold barrier
  split
  · exact stabilized p node.id safe.live safe.window rfl (.inl rfl)
  · by_cases same : other.id = node.id
    · have : other = node := by
        have := safe.live
        rw [same, live] at this
        exact (Option.some.inj this).symm
      subst this
      exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨safe.window, by simpa using same⟩)

/-- A barrier covers what it goes through. -/
theorem barrier_own {node : Inode} (whole : Whole p next)
    (live : p.live.inode node.id = some node) : Safe (barrier p node) node := by
  refine ⟨by rw [barrier_live]; exact live, ?_⟩
  unfold barrier
  split
  · next kind =>
    obtain ⟨window, inside, here⟩ := whole.file node (inode_some live).1
    exact stabilized p node.id live inside here (.inr ⟨kind, .inl rfl⟩)
  · exact List.mem_append_right _ List.mem_cons_self

/-- A directory's barrier covers that the directories in it are directories. -/
theorem barrier_child {node child : Inode} (whole : Whole p next) (kind : node.kind = .directory)
    (named : p.live.binding node.id name = some child.id)
    (live : p.live.inode child.id = some child) (directory : child.kind = .directory) :
    Safe (barrier p node) child := by
  refine ⟨by rw [barrier_live]; exact live, ?_⟩
  unfold barrier
  rw [ite_eq_left kind]
  obtain ⟨window, inside, here⟩ := whole.file child (inode_some live).1
  exact stabilized p node.id live inside here (.inr ⟨directory, .inr ⟨name, named⟩⟩)

end Changes

end FvapiProof.Store.CrashDisk
