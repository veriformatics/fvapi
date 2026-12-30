import FvapiSpec.StoreNative

/-! U4B: the kernel text `FvapiSpec.StoreNative` adds no crash behaviour of its own. From a sound
state every answer leaves a sound state, and what it did to the disk = a chain of the reviewed
`PersistenceStep` (`after_steps`; the store's root is a name for an inode, no part of a step). A
power loss leaves a disk to start with, sound again, however often it comes (`powerLoss_some`,
`powerLoss_whole`). A machine that starts holds its image: each file of it + each name under a
directory of it (`started_safe`, `started_image`). `publish_safe` = the text at work on one
object. -/
namespace FvapiProof.Store.NativeKernel

open FvapiSpec.Store FvapiSpec.StoreNative

theorem _root_.FvapiSpec.StoreNative.Steps.one {p q : Persistence} (one : PersistenceStep p q) :
    Steps p q := .step .refl one

theorem _root_.FvapiSpec.StoreNative.Steps.trans {p q r : Persistence} (first : Steps p q)
    (rest : Steps q r) : Steps p r := by
  induction rest with
  | refl => exact first
  | step _ last ih => exact .step ih last

/-- What a directory's window keeps: its own stable names, each once, + no number still to come. -/
structure Sound (next : Nat) (window : DirectoryWindow) : Prop where
  once : (window.stable.map Binding.name).Nodup
  own : ∀ binding ∈ window.stable, binding.parent = window.directory
  known : ∀ version ∈ window.stable :: window.pending, ∀ binding ∈ version, binding.inode < next

/-- Every live inode has its one window, every name is there once, and no number still to come is
used, a dangling name's + a lost directory's included. -/
structure Whole (p : Persistence) (next : Nat) : Prop where
  inodes : ∀ node ∈ p.live.inodes, node.id < next
  names : ∀ binding ∈ p.live.bindings, binding.inode < next
  once : (p.live.bindings.map fun binding => (binding.parent, binding.name)).Nodup
  files : ∀ window ∈ p.files, window.inode < next ∧
    ∀ node, window.stable = some node → node.id = window.inode
  filesOnce : (p.files.map FileWindow.inode).Nodup
  file : ∀ node ∈ p.live.inodes, ∃ window ∈ p.files, window.inode = node.id
  directories : ∀ window ∈ p.directories, window.directory < next ∧ Sound next window
  directoriesOnce : (p.directories.map DirectoryWindow.directory).Nodup
  directory : ∀ node ∈ p.live.inodes, node.kind = .directory →
    ∃ window ∈ p.directories, window.directory = node.id
  unselected : p.selector.initialized = false
  owners : ∀ binding ∈ p.live.bindings, binding.parent < next

section Lists

variable {α : Type}

theorem sublist_once {β : Type} {f : α → β} {xs ys : List α} (part : xs.Sublist ys)
    (once : (ys.map f).Nodup) : (xs.map f).Nodup :=
  List.Sublist.nodup (List.Sublist.map _ part) once

/-- Keys as fine as others that are there once are there once. -/
theorem finer_once {β γ : Type} {f : α → β} {g : α → γ} {xs : List α}
    (finer : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → g a = g b) (once : (xs.map g).Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons first rest ih =>
    rw [List.map_cons, List.nodup_cons] at once ⊢
    refine ⟨fun twice => once.1 ?_, ih (fun a there b here => finer a (List.mem_cons_of_mem _ there)
      b (List.mem_cons_of_mem _ here)) once.2⟩
    obtain ⟨other, there, same⟩ := List.mem_map.mp twice
    exact List.mem_map.mpr ⟨other, there, finer other (List.mem_cons_of_mem _ there) first
      List.mem_cons_self same⟩

theorem append_once {β : Type} {f : α → β} {xs ys : List α} (first : (xs.map f).Nodup)
    (rest : (ys.map f).Nodup) (apart : ∀ x ∈ xs, ∀ y ∈ ys, f x ≠ f y) :
    ((xs ++ ys).map f).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨first, rest, ?_⟩
  intro a left b right
  obtain ⟨x, there, rfl⟩ := List.mem_map.mp left
  obtain ⟨y, here, rfl⟩ := List.mem_map.mp right
  exact apart x there y here

/-- The one item of a key, where every key is there once. -/
theorem filter_only {f : α → Nat} {xs : List α} {x : α} (once : (xs.map f).Nodup)
    (inside : x ∈ xs) : xs.filter (fun y => f y == f x) = [x] := by
  induction xs with
  | nil => cases inside
  | cons first rest ih =>
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.filter_cons]
    rcases List.mem_cons.mp inside with rfl | later
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [List.filter_eq_nil_iff.mpr]
      intro y there
      simp only [beq_iff_eq]
      exact fun twice => once.1 (twice ▸ List.mem_map.mpr ⟨y, there, rfl⟩)
    · have other : (f first == f x) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun twice => once.1 (twice ▸ List.mem_map.mpr ⟨x, later, rfl⟩)
      simp only [other, Bool.false_eq_true, ↓reduceIte]
      exact ih once.2 later

theorem find_congr {p q : α → Bool} {xs : List α} (same : ∀ x ∈ xs, p x = q x) :
    xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons first rest ih =>
    rw [List.find?_cons, List.find?_cons, same first List.mem_cons_self,
      ih fun x there => same x (List.mem_cons_of_mem _ there)]

theorem mem_put {f : α → Nat} {xs ys : List α} {k : Nat} {x : α}
    (inside : x ∈ xs.filter (fun x => f x != k) ++ ys) : (x ∈ xs ∧ f x ≠ k) ∨ x ∈ ys := by
  rcases List.mem_append.mp inside with kept | put
  · have := List.mem_filter.mp kept
    exact .inl ⟨this.1, by simpa using this.2⟩
  · exact .inr put

theorem kept_put {f : α → Nat} {xs ys : List α} {k : Nat} {x : α} (inside : x ∈ xs)
    (other : f x ≠ k) : x ∈ xs.filter (fun x => f x != k) ++ ys :=
  List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨inside, by simpa using other⟩))

/-- The items of one key replaced by others of that key. -/
theorem put_once {f : α → Nat} {xs ys : List α} {k : Nat} (all : ∀ y ∈ ys, f y = k)
    (once : (xs.map f).Nodup) (own : (ys.map f).Nodup) :
    ((xs.filter (fun x => f x != k) ++ ys).map f).Nodup := by
  refine append_once (sublist_once List.filter_sublist once) own ?_
  intro x there y here
  rw [all y here]
  simpa using (List.mem_filter.mp there).2

theorem changed_once {f : α → Nat} {g : α → α} {xs : List α} (same : ∀ x, f (g x) = f x)
    (once : (xs.map f).Nodup) : ((xs.map g).map f).Nodup := by
  have kept : xs.map (f ∘ g) = xs.map f := List.map_congr_left fun x _ => same x
  rw [List.map_map, kept]
  exact once

theorem inode_some {image : Image} {id : Nat} {node : Inode} (found : image.inode id = some node) :
    node ∈ image.inodes ∧ node.id = id :=
  ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

theorem binding_some {image : Image} {parent id : Nat} {name : String}
    (found : image.binding parent name = some id) : ∃ binding ∈ image.bindings,
      binding.inode = id := by
  obtain ⟨binding, there, same⟩ := Option.map_eq_some_iff.mp found
  exact ⟨binding, List.mem_of_find?_eq_some there, same⟩

/-- One directory's names, each once. -/
theorem names_once {bindings : List Binding} {parent : Nat}
    (once : (bindings.map fun binding => (binding.parent, binding.name)).Nodup) :
    ((bindings.filter fun binding => binding.parent == parent).map Binding.name).Nodup := by
  refine finer_once ?_ (sublist_once List.filter_sublist once)
  intro a there b here same
  have left : a.parent = parent := by simpa using (List.mem_filter.mp there).2
  have right : b.parent = parent := by simpa using (List.mem_filter.mp here).2
  rw [left, right, same]

end Lists

section Changes

variable {p : Persistence} {next : Nat}

theorem bound_step {name : String} {inode : Option Nat} (whole : Whole p next)
    {window : DirectoryWindow} (inside : window ∈ p.directories) :
    PersistenceStep p (bound p window.directory name inode) := by
  have step := PersistenceStep.namespace (p := p) (name := name) (inode := inode) inside rfl
    (.inr (.inr whole.unselected))
  unfold bound
  simp only [filter_only whole.directoriesOnce inside, List.map_cons, List.map_nil]
  exact step

theorem bound_whole {directory : Nat} {name : String} {inode : Option Nat} (whole : Whole p next)
    (owner : directory < next) (target : ∀ id, inode = some id → id < next) :
    Whole (bound p directory name inode) next := by
  have names : ∀ binding ∈ (bound p directory name inode).live.bindings, binding.inode < next := by
    intro binding inside
    rcases List.mem_append.mp inside with kept | put
    · exact whole.names binding (List.mem_filter.mp kept).1
    · obtain ⟨id, given, rfl⟩ := List.mem_map.mp put
      exact target id (Option.mem_toList.mp given)
  refine ⟨whole.inodes, names, ?_, whole.files, whole.filesOnce, whole.file, ?_, ?_, ?_,
    whole.unselected, ?_⟩
  · refine append_once (sublist_once List.filter_sublist whole.once) ?_ ?_
    · cases inode <;> simp
    · intro x there y here
      obtain ⟨id, _, rfl⟩ := List.mem_map.mp here
      have other := (List.mem_filter.mp there).2
      intro same
      simp only [Prod.mk.injEq] at same
      simp only [same.1, same.2, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_eq_true] at other
  · intro window inside
    rcases mem_put (f := DirectoryWindow.directory) inside with ⟨kept, _⟩ | put
    · exact whole.directories window kept
    · obtain ⟨old, there, rfl⟩ := List.mem_map.mp put
      obtain ⟨below, once, own, known⟩ := whole.directories old (List.mem_filter.mp there).1
      refine ⟨below, once, own, ?_⟩
      intro version is binding inside
      rcases List.mem_cons.mp is with rfl | later
      · exact known _ List.mem_cons_self binding inside
      · rcases List.mem_append.mp later with before | new
        · exact known _ (List.mem_cons_of_mem _ before) binding inside
        · rw [List.mem_singleton.mp new] at inside
          exact names binding (List.mem_filter.mp inside).1
  · refine put_once ?_ whole.directoriesOnce
      (changed_once (fun _ => rfl) (sublist_once List.filter_sublist whole.directoriesOnce))
    intro y put
    obtain ⟨old, there, rfl⟩ := List.mem_map.mp put
    simpa using (List.mem_filter.mp there).2
  · intro node inside kind
    obtain ⟨window, there, here⟩ := whole.directory node inside kind
    by_cases same : window.directory = directory
    · exact ⟨_, List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨window, List.mem_filter.mpr ⟨there, by simpa using same⟩, rfl⟩)), here⟩
    · exact ⟨window, kept_put (f := DirectoryWindow.directory) there same, here⟩
  · intro binding inside
    rcases List.mem_append.mp inside with kept | put
    · exact whole.owners binding (List.mem_filter.mp kept).1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp put
      exact owner

theorem created_steps {node : Inode} (whole : Whole p next) (fresh : node.id = next) :
    Steps p (created p node) := by
  have unused : p.live.inode node.id = none := by
    cases found : p.live.inode node.id with
    | none => rfl
    | some old =>
      obtain ⟨inside, same⟩ := inode_some found
      have := whole.inodes old inside
      omega
  have first := PersistenceStep.fileCreation (p := p) (node := node) unused (by
    intro window inside same
    have := (whole.files window inside).1
    omega)
  unfold created
  by_cases folder : node.kind = .directory
  · simp only [folder, ↓reduceIte]
    exact .step (.one first) (.directoryCreation (by
      intro window inside same
      have := (whole.directories window inside).1
      omega))
  · simp only [folder, ↓reduceIte, List.append_nil]
    exact .one first

theorem created_whole {node : Inode} (whole : Whole p next) (fresh : node.id = next) :
    Whole (created p node) (next + 1) := by
  have old : ∀ {x : Inode}, x ∈ (created p node).live.inodes → x ∈ p.live.inodes ∨ x = node := by
    intro x inside
    rcases mem_put (f := Inode.id) inside with ⟨kept, _⟩ | put
    · exact .inl kept
    · exact .inr (List.mem_singleton.mp put)
  refine ⟨?_, fun binding inside => Nat.lt_succ_of_lt (whole.names binding inside), whole.once,
    ?_, ?_, ?_, ?_, ?_, ?_, whole.unselected,
    fun binding inside => Nat.lt_succ_of_lt (whole.owners binding inside)⟩
  · intro x inside
    rcases old inside with kept | rfl
    · exact Nat.lt_succ_of_lt (whole.inodes x kept)
    · omega
  · intro window inside
    rcases List.mem_append.mp inside with kept | put
    · exact ⟨Nat.lt_succ_of_lt (whole.files window kept).1, (whole.files window kept).2⟩
    · rw [List.mem_singleton.mp put]
      exact ⟨by dsimp only; omega, fun _ none => by cases none⟩
  · refine append_once whole.filesOnce (by simp) ?_
    intro x there y here
    rw [List.mem_singleton.mp here]
    have := (whole.files x there).1
    dsimp only
    omega
  · intro x inside
    rcases old inside with kept | rfl
    · obtain ⟨window, there, here⟩ := whole.file x kept
      exact ⟨window, List.mem_append.mpr (.inl there), here⟩
    · exact ⟨_, List.mem_append.mpr (.inr List.mem_cons_self), rfl⟩
  · intro window inside
    rcases List.mem_append.mp inside with kept | put
    · obtain ⟨below, once, own, known⟩ := whole.directories window kept
      exact ⟨Nat.lt_succ_of_lt below, once, own, fun version is binding there =>
        Nat.lt_succ_of_lt (known version is binding there)⟩
    · split at put
      · rw [List.mem_singleton.mp put]
        refine ⟨by dsimp only; omega, List.nodup_nil, fun _ none => (by cases none), ?_⟩
        intro version is binding there
        rw [List.mem_singleton.mp is] at there
        cases there
      · cases put
  · refine append_once whole.directoriesOnce (by split <;> simp) ?_
    intro x there y here
    split at here
    · rw [List.mem_singleton.mp here]
      have := (whole.directories x there).1
      dsimp only
      omega
    · cases here
  · intro x inside kind
    rcases old inside with kept | rfl
    · obtain ⟨window, there, here⟩ := whole.directory x kept kind
      exact ⟨window, List.mem_append.mpr (.inl there), here⟩
    · refine ⟨⟨x.id, [], []⟩, List.mem_append.mpr (.inr ?_), rfl⟩
      simp only [kind, ↓reduceIte, List.mem_singleton]

theorem rewritten_step {node old : Inode} (whole : Whole p next)
    (live : p.live.inode node.id = some old) : PersistenceStep p (rewritten p node) := by
  obtain ⟨inside, same⟩ := inode_some live
  obtain ⟨window, there, here⟩ := whole.file old inside
  have step := PersistenceStep.fileMutation (p := p) (node := node) there (here.trans same)
  have only := filter_only whole.filesOnce there
  rw [here, same] at only
  unfold rewritten
  simp only [only, List.map_cons, List.map_nil]
  exact step

theorem rewritten_whole {node old : Inode} (whole : Whole p next)
    (live : p.live.inode node.id = some old) (kind : node.kind = old.kind) :
    Whole (rewritten p node) next := by
  obtain ⟨here, same⟩ := inode_some live
  have back : ∀ {x : Inode}, x ∈ (rewritten p node).live.inodes →
      ∃ y ∈ p.live.inodes, y.id = x.id ∧ y.kind = x.kind := by
    intro x inside
    rcases mem_put (f := Inode.id) inside with ⟨kept, _⟩ | put
    · exact ⟨x, kept, rfl, rfl⟩
    · rw [List.mem_singleton.mp put]
      exact ⟨old, here, same, kind.symm⟩
  refine ⟨?_, whole.names, whole.once, ?_, ?_, ?_, whole.directories, whole.directoriesOnce, ?_,
    whole.unselected, whole.owners⟩
  · intro x inside
    obtain ⟨y, there, id, _⟩ := back inside
    exact id ▸ whole.inodes y there
  · intro window inside
    rcases mem_put (f := FileWindow.inode) inside with ⟨kept, _⟩ | put
    · exact whole.files window kept
    · obtain ⟨before, there, rfl⟩ := List.mem_map.mp put
      exact whole.files before (List.mem_filter.mp there).1
  · refine put_once ?_ whole.filesOnce
      (changed_once (fun _ => rfl) (sublist_once List.filter_sublist whole.filesOnce))
    intro y put
    obtain ⟨before, there, rfl⟩ := List.mem_map.mp put
    simpa using (List.mem_filter.mp there).2
  · intro x inside
    obtain ⟨y, there, id, _⟩ := back inside
    obtain ⟨window, isIn, at'⟩ := whole.file y there
    by_cases own : window.inode = node.id
    · exact ⟨_, List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨window, List.mem_filter.mpr ⟨isIn, by simpa using own⟩, rfl⟩)), at'.trans id⟩
    · exact ⟨window, kept_put (f := FileWindow.inode) isIn own, at'.trans id⟩
  · intro x inside folder
    obtain ⟨y, there, id, kind⟩ := back inside
    rw [← id]
    exact whole.directory y there (kind.trans folder)

theorem sealed_step {node : Inode} (whole : Whole p next)
    (live : p.live.inode node.id = some node) : PersistenceStep p (barrier p node) := by
  obtain ⟨inside, _⟩ := inode_some live
  unfold barrier
  by_cases folder : node.kind = .directory
  · obtain ⟨window, there, here⟩ := whole.directory node inside folder
    simp only [folder, ↓reduceIte]
    have step := PersistenceStep.directoryBarrier (p := p) there
    rw [here] at step
    exact step
  · obtain ⟨window, there, here⟩ := whole.file node inside
    simp only [folder, ↓reduceIte]
    exact .fileBarrier live there here

/-- What a directory's barrier makes of one file window. -/
private def settled (p : Persistence) (directory : Nat) (window : FileWindow) : FileWindow :=
  match p.live.inode window.inode with
  | some node =>
      if node.kind == .directory && (node.id == directory ||
        p.live.bindings.any (fun binding => binding.parent == directory && binding.inode ==
          node.id)) then
        ⟨node.id, some node, []⟩
      else window
  | none => window

theorem settled_same (directory : Nat) (window : FileWindow) :
    (settled p directory window).inode = window.inode := by
  unfold settled
  split
  · next node found =>
    split
    · exact (inode_some found).2
    · rfl
  · rfl

theorem sealed_whole {node : Inode} (whole : Whole p next)
    (live : p.live.inode node.id = some node) : Whole (barrier p node) next := by
  obtain ⟨here, _⟩ := inode_some live
  unfold barrier
  by_cases folder : node.kind = .directory
  · simp only [folder, ↓reduceIte]
    refine ⟨whole.inodes, whole.names, whole.once, ?_, changed_once (settled_same node.id)
      whole.filesOnce, ?_, ?_, ?_, ?_, whole.unselected, whole.owners⟩
    · intro window inside
      obtain ⟨old, there, rfl⟩ := List.mem_map.mp inside
      obtain ⟨below, own⟩ := whole.files old there
      refine ⟨(settled_same node.id old).symm ▸ below, ?_⟩
      intro kept is
      change (settled p node.id old).stable = some kept at is
      change kept.id = (settled p node.id old).inode
      unfold settled at is ⊢
      split at is
      · split at is
        · next sealed => simp only [sealed, ↓reduceIte]; cases is; rfl
        · next plain => simp only [plain, Bool.false_eq_true, ↓reduceIte]; exact own kept is
      · exact own kept is
    · intro x inside
      obtain ⟨window, there, at'⟩ := whole.file x inside
      exact ⟨_, List.mem_map.mpr ⟨window, there, rfl⟩, (settled_same node.id window).trans at'⟩
    · intro window inside
      rcases mem_put (f := DirectoryWindow.directory) inside with ⟨kept, _⟩ | put
      · exact whole.directories window kept
      · rw [List.mem_singleton.mp put]
        refine ⟨whole.inodes node here, names_once whole.once, ?_, ?_⟩
        · intro binding there
          simpa using (List.mem_filter.mp there).2
        · intro version is binding there
          rw [List.mem_singleton.mp is] at there
          exact whole.names binding (List.mem_filter.mp there).1
    · refine put_once ?_ whole.directoriesOnce (by simp)
      intro y put
      rw [List.mem_singleton.mp put]
    · intro x inside kind
      obtain ⟨window, there, at'⟩ := whole.directory x inside kind
      by_cases own : window.directory = node.id
      · exact ⟨_, List.mem_append.mpr (.inr List.mem_cons_self), own.symm.trans at'⟩
      · exact ⟨window, kept_put (f := DirectoryWindow.directory) there own, at'⟩
  · simp only [folder, ↓reduceIte]
    refine ⟨whole.inodes, whole.names, whole.once, ?_, ?_, ?_, whole.directories,
      whole.directoriesOnce, whole.directory, whole.unselected, whole.owners⟩
    · intro window inside
      rcases mem_put (f := FileWindow.inode) inside with ⟨kept, _⟩ | put
      · exact whole.files window kept
      · rw [List.mem_singleton.mp put]
        exact ⟨whole.inodes node here, fun _ is => by cases is; rfl⟩
    · refine put_once ?_ whole.filesOnce (by simp)
      intro y put
      rw [List.mem_singleton.mp put]
    · intro x inside
      obtain ⟨window, there, at'⟩ := whole.file x inside
      by_cases own : window.inode = node.id
      · exact ⟨_, List.mem_append.mpr (.inr List.mem_cons_self), own.symm.trans at'⟩
      · exact ⟨window, kept_put (f := FileWindow.inode) there own, at'⟩

end Changes

section Calls

variable {k : Kernel}

theorem folder_some {directory : Nat} {folder : Inode} (found : k.folder directory = some folder) :
    folder ∈ k.disk.live.inodes ∧ folder.kind = .directory := by
  have := Option.filter_eq_some_iff.mp found
  obtain ⟨held, _, live⟩ := Option.bind_eq_some_iff.mp this.1
  exact ⟨(inode_some live).1, by simpa using this.2⟩

theorem _root_.FvapiSpec.StoreNative.Did.of {p q : Persistence} (steps : Steps p q) : Did p q :=
  ⟨q, steps, rfl⟩

theorem bound_did {directory : Nat} {name : String} {inode : Option Nat}
    (whole : Whole k.disk k.next) {folder : Inode} (found : k.folder directory = some folder) :
    Steps k.disk (bound k.disk folder.id name inode) := by
  obtain ⟨window, there, here⟩ :=
    whole.directory folder (folder_some found).1 (folder_some found).2
  rw [← here]
  exact .one (bound_step whole there)

theorem moved_did {directory : Nat} {source target : String} {inode : Nat}
    (whole : Whole k.disk k.next) {folder : Inode} (found : k.folder directory = some folder)
    (below : inode < k.next) :
    Steps k.disk (moved k.disk folder.id source target inode) ∧
      Whole (moved k.disk folder.id source target inode) k.next := by
  have owner := whole.inodes _ (folder_some found).1
  have half := bound_whole (directory := folder.id) (name := target) (inode := some inode) whole
    owner fun _ is => by cases is; exact below
  refine ⟨.trans (q := bound k.disk folder.id target (some inode)) (bound_did whole found) ?_,
    bound_whole half owner fun _ is => by cases is⟩
  obtain ⟨window, there, here⟩ :=
    half.directory folder (folder_some found).1 (folder_some found).2
  unfold moved
  rw [← here] at half there ⊢
  exact .one (bound_step half there)

theorem made_did {directory : Nat} {name : String} {kind : NodeKind}
    (whole : Whole k.disk k.next) {folder : Inode} (found : k.folder directory = some folder) :
    Did k.disk (made k folder name kind).disk ∧
      Whole (made k folder name kind).disk (made k folder name kind).next := by
  let node : Inode := ⟨k.next, folder.device, kind, []⟩
  have steps := created_steps (node := node) whole rfl
  have grown := created_whole (node := node) whole rfl
  have inside : folder ∈ (created k.disk node).live.inodes := by
    refine kept_put (f := Inode.id) (folder_some found).1 ?_
    have := whole.inodes folder (folder_some found).1
    simp only [node]
    omega
  obtain ⟨window, there, here⟩ := grown.directory folder inside (folder_some found).2
  have named := bound_step (name := name) (inode := some node.id) grown there
  rw [here] at named
  have finished := bound_whole (directory := folder.id) (name := name) (inode := some node.id) grown
    (grown.inodes _ inside) fun _ is => by cases is; exact Nat.lt_succ_self _
  unfold made
  dsimp only
  split
  · exact ⟨⟨_, .step steps named, rfl⟩, ⟨finished.inodes, finished.names, finished.once,
      finished.files, finished.filesOnce, finished.file, finished.directories,
      finished.directoriesOnce, finished.directory, finished.unselected, finished.owners⟩⟩
  · exact ⟨.of (.step steps named), finished⟩

theorem renamed_did {call : Call} {next : Kernel} (whole : Whole k.disk k.next)
    (changed : renamed k call = some next) :
    Did k.disk next.disk ∧ Whole next.disk next.next := by
  have below : ∀ {parent id : Nat} {name : String},
      k.disk.live.binding parent name = some id → id < k.next := by
    intro parent id name found
    obtain ⟨binding, there, same⟩ := binding_some found
    exact same ▸ whole.names binding there
  cases call <;> simp only [renamed, Option.bind_eq_bind, Option.bind_eq_some_iff] at changed <;>
    try contradiction
  case createFile directory name =>
    obtain ⟨folder, found, rest⟩ := changed
    split at rest
    · cases rest
    · cases rest; exact made_did whole found
  case makeDirectory directory name =>
    obtain ⟨folder, found, rest⟩ := changed
    split at rest
    · cases rest
    · cases rest; exact made_did whole found
  case renameNew directory source target =>
    obtain ⟨folder, found, inode, is, rest⟩ := changed
    split at rest
    · cases rest
    · cases rest
      have moved := moved_did whole found (source := source) (target := target) (below is)
      exact ⟨.of moved.1, moved.2⟩
  case link directory source target =>
    obtain ⟨folder, found, inode, is, rest⟩ := changed
    split at rest
    · cases rest
    · cases rest
      exact ⟨.of (bound_did whole found), bound_whole whole (whole.inodes _ (folder_some found).1)
        fun _ same => by cases same; exact below is⟩
  case unlink directory name =>
    obtain ⟨folder, found, inode, _, rest⟩ := changed
    cases rest
    exact ⟨.of (bound_did whole found), bound_whole whole (whole.inodes _ (folder_some found).1)
      fun _ none => by cases none⟩
  case replace directory source target =>
    obtain ⟨folder, found, inode, is, rest⟩ := changed
    split at rest
    · cases rest; exact ⟨.of .refl, whole⟩
    · cases rest
      have moved := moved_did whole found (source := source) (target := target) (below is)
      exact ⟨.of moved.1, moved.2⟩

theorem node_live {file : Nat} {node : Inode} (found : k.node file = some node) :
    k.disk.live.inode node.id = some node := by
  obtain ⟨held, _, live⟩ := Option.bind_eq_some_iff.mp found
  rw [(inode_some live).2]
  exact live

theorem put_did {honest : Bool} {file : Nat} {bytes : Bytes} {next : Kernel}
    (whole : Whole k.disk k.next) (done : put { k with honest } file bytes = some next) :
    Did k.disk next.disk ∧ Whole next.disk next.next := by
  unfold put at done
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at done
  obtain ⟨held, _, node, found, rest⟩ := done
  split at rest
  · cases rest
  · cases rest
    have live := node_live found
    exact ⟨.of (.one (rewritten_step whole live)), rewritten_whole whole live rfl⟩

theorem opened_did {file inode : Nat} {next : Kernel}
    (inside : next ∈ opened k file inode) : next.disk = k.disk ∧ next.next = k.next := by
  unfold opened at inside
  split at inside
  · cases inside
  · rw [List.mem_singleton.mp inside]; exact ⟨rfl, rfl⟩

/-- Every answer: a chain of reviewed steps on the disk, and a sound state again. -/
theorem after_steps {call : Call} {answer : Reply} {next : Kernel} (whole : Whole k.disk k.next)
    (inside : next ∈ after k call answer) :
    Did k.disk next.disk ∧ Whole next.disk next.next := by
  have same : ∀ {n : Kernel}, n.disk = k.disk → n.next = k.next →
      Did k.disk n.disk ∧ Whole n.disk n.next := by
    intro n disk number
    rw [disk, number]
    exact ⟨.of .refl, whole⟩
  unfold after at inside
  split at inside
  -- no error
  · cases inside
  -- close: done, errno
  · split at inside
    · cases inside
    · rw [List.mem_singleton.mp inside]; exact same rfl rfl
  · split at inside
    · cases inside
    · rw [List.mem_singleton.mp inside]; exact same rfl rfl
  -- a barrier that failed
  · rw [List.mem_singleton.mp inside]; exact same rfl rfl
  -- a write that failed
  · rcases List.mem_cons.mp inside with rfl | some'
    · exact same rfl rfl
    · obtain ⟨_, _, done⟩ := List.mem_filterMap.mp some'
      exact put_did whole done
  -- any other errno
  · rcases List.mem_cons.mp inside with rfl | changed
    · exact same rfl rfl
    · exact renamed_did whole (Option.mem_toList.mp changed)
  -- openParent, openAt, createFile
  · have := opened_did inside
    exact same this.1 this.2
  · split at inside
    · split at inside
      · have := opened_did inside
        exact same this.1 this.2
      · cases inside
    · cases inside
  · split at inside
    · next made found =>
      have := opened_did inside
      rw [this.1, this.2]
      exact renamed_did whole found
    · cases inside
  -- the five that change names
  · exact renamed_did whole (Option.mem_toList.mp inside)
  · exact renamed_did whole (Option.mem_toList.mp inside)
  · exact renamed_did whole (Option.mem_toList.mp inside)
  · exact renamed_did whole (Option.mem_toList.mp inside)
  · exact renamed_did whole (Option.mem_toList.mp inside)
  -- stat, read, write
  · split at inside
    · split at inside
      · rw [List.mem_singleton.mp inside]; exact same rfl rfl
      · cases inside
    · cases inside
  · split at inside
    · split at inside
      · rw [List.mem_singleton.mp inside]; exact same rfl rfl
      · cases inside
    · cases inside
  · split at inside
    · cases inside
    · split at inside
      · rw [List.mem_singleton.mp inside]; exact same rfl rfl
      · obtain ⟨_, done, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
        have did := put_did (honest := k.honest) whole done
        exact did
  -- a barrier that succeeded
  · split at inside
    · next node found =>
      rw [List.mem_singleton.mp inside]
      split
      · have live := node_live found
        exact ⟨.of (.one (sealed_step whole live)), sealed_whole whole live⟩
      · exact same rfl rfl
    · cases inside
  -- lock, random, everything else
  · split at inside
    · cases inside
    · rw [List.mem_singleton.mp inside]; exact same rfl rfl
  · split at inside
    · rw [List.mem_singleton.mp inside]; exact same rfl rfl
    · cases inside
  · cases inside

/-- The conformance driver reads off the file's size how far a failed write came: the state it then
goes on with is one of `after`'s. -/
theorem put_after {file count code : Nat} {bytes : Bytes} {next : Kernel}
    (part : count < bytes.length) (done : put { k with honest := k.honest && code + 1 == 4 } file
      (bytes.take (count + 1)) = some next) :
    next ∈ after k (.write file bytes) (.errno (code + 1)) :=
  List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨count, List.mem_range.mpr part, done⟩)

end Calls

section Starts

variable {image : Image} (parent root : Nat) {number : Nat}

theorem started_whole (distinct : Distinct image) (inodes : ∀ node ∈ image.inodes, node.id < number)
    (names : ∀ binding ∈ image.bindings, binding.inode < number)
    (owners : ∀ binding ∈ image.bindings, binding.parent < number) :
    Whole (started parent root number image).disk (started parent root number image).next := by
  refine ⟨inodes, names, distinct.2, ?_, ?_, ?_, ?_, ?_, ?_, rfl, owners⟩
  · intro window inside
    obtain ⟨node, there, rfl⟩ := List.mem_map.mp inside
    exact ⟨inodes node there, fun _ is => by cases is; rfl⟩
  · change ((image.inodes.map _).map FileWindow.inode).Nodup
    rw [List.map_map]
    exact distinct.1
  · intro node inside
    exact ⟨_, List.mem_map.mpr ⟨node, inside, rfl⟩, rfl⟩
  · intro window inside
    obtain ⟨node, there, rfl⟩ := List.mem_map.mp inside
    refine ⟨inodes node (List.mem_filter.mp there).1, names_once distinct.2, ?_, ?_⟩
    · intro binding here
      simpa using (List.mem_filter.mp here).2
    · intro version is binding here
      rw [List.mem_singleton.mp is] at here
      exact names binding (List.mem_filter.mp here).1
  · change (((image.inodes.filter _).map _).map DirectoryWindow.directory).Nodup
    rw [List.map_map]
    exact sublist_once List.filter_sublist distinct.1
  · intro node inside kind
    exact ⟨_, List.mem_map.mpr ⟨node, List.mem_filter.mpr ⟨inside, by simpa using kind⟩, rfl⟩, rfl⟩

/-- A machine that starts loses to the next power loss no file of its image, and no name under a
directory of its image. A name whose directory was lost already may go as well. -/
theorem started_safe {later : Image}
    (lost : CrashImage (started parent root number image).disk later) :
    (∀ node ∈ image.inodes, later.inode node.id = some node) ∧
      ∀ node ∈ image.inodes, node.kind = .directory → ∀ name,
        later.binding node.id name = image.binding node.id name := by
  constructor
  · intro node inside
    have := lost.1 ⟨node.id, some node, []⟩ (List.mem_map.mpr ⟨node, inside, rfl⟩)
    simpa [FileCrashChoice] using this
  · intro node inside kind name
    have := lost.2.2.1
      ⟨node.id, image.bindings.filter (fun binding => binding.parent == node.id), []⟩
      (List.mem_map.mpr ⟨node, List.mem_filter.mpr ⟨inside, by simpa using kind⟩, rfl⟩) name
    obtain ⟨version, is, found⟩ := this
    rw [List.mem_singleton.mp is] at found
    dsimp only at found
    rw [found]
    unfold Image.binding
    rw [List.find?_filter]
    simp only [Bool.decide_and, Bool.decide_eq_true]

theorem inode_of_mem (unique : (image.inodes.map Inode.id).Nodup) {node : Inode}
    (inside : node ∈ image.inodes) : image.inode node.id = some node := by
  unfold Image.inode
  rw [← List.head?_filter, filter_only (f := Inode.id) unique inside]
  rfl

theorem binding_of_mem (unique : Distinct image) {binding : Binding}
    (inside : binding ∈ image.bindings) :
    image.binding binding.parent binding.name = some binding.inode := by
  unfold Image.binding
  have once := unique.2
  generalize image.bindings = all at inside once
  induction all with
  | nil => cases inside
  | cons first rest ih =>
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.find?_cons]
    rcases List.mem_cons.mp inside with rfl | later
    · simp only [beq_self_eq_true, Bool.and_self, Option.map_some]
    · split
      · next same =>
        simp only [Bool.and_eq_true, beq_iff_eq] at same
        exact absurd (List.mem_map.mpr ⟨binding, later, by rw [same.1, same.2]⟩) once.1
      · exact ih later once.2

/-- A whole image is one that a machine started with it may find again. -/
theorem started_image (valid : image.Valid) :
    CrashImage (started parent root number image).disk image := by
  obtain ⟨unique, _, bindings⟩ := valid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro window inside
    obtain ⟨node, there, rfl⟩ := List.mem_map.mp inside
    simp only [FileCrashChoice, ↓reduceIte]
    exact inode_of_mem unique there
  · intro node inside
    exact ⟨_, List.mem_map.mpr ⟨node, inside, rfl⟩, rfl⟩
  · intro window inside name
    obtain ⟨node, there, rfl⟩ := List.mem_map.mp inside
    refine ⟨_, List.mem_cons_self, ?_⟩
    unfold Image.binding
    dsimp only
    rw [List.find?_filter]
    simp only [Bool.decide_and, Bool.decide_eq_true]
  · intro binding inside
    obtain ⟨folder, child, found, kind, _⟩ := bindings binding inside
    obtain ⟨there, same⟩ := inode_some found
    exact ⟨_, List.mem_map.mpr ⟨folder, List.mem_filter.mpr ⟨there, by simpa using kind⟩, rfl⟩,
      same⟩
  · simp only [SelectorCrashChoice, started, ↓reduceIte]

end Starts

/-! A power loss: what is stable is one of the disks it may leave. -/
section Losses

theorem sure_inode : ∀ {files : List FileWindow}, (files.map FileWindow.inode).Nodup →
    (∀ window ∈ files, ∀ node, window.stable = some node → node.id = window.inode) →
    ∀ window ∈ files, (files.filterMap FileWindow.stable).find?
      (fun node => node.id == window.inode) = window.stable := by
  intro files
  induction files with
  | nil => intro _ _ window inside; cases inside
  | cons first rest ih =>
    intro once own window inside
    rw [List.map_cons, List.nodup_cons] at once
    have others : ∀ window ∈ rest, ∀ node, window.stable = some node → node.id = window.inode :=
      fun window there => own window (List.mem_cons_of_mem _ there)
    rw [List.filterMap_cons]
    rcases List.mem_cons.mp inside with rfl | later
    · cases kept : window.stable with
      | none =>
        dsimp only
        rw [List.find?_eq_none]
        intro node there
        obtain ⟨other, isIn, is⟩ := List.mem_filterMap.mp there
        simp only [beq_iff_eq]
        intro same
        exact once.1 (List.mem_map.mpr ⟨other, isIn, (others other isIn node is).symm.trans same⟩)
      | some node =>
        dsimp only
        rw [List.find?_cons_of_pos (by simp [own window List.mem_cons_self node kept])]
    · have apart : first.inode ≠ window.inode := fun same =>
        once.1 (List.mem_map.mpr ⟨window, later, same.symm⟩)
      cases kept : first.stable with
      | none => exact ih once.2 others window later
      | some node =>
        dsimp only
        rw [List.find?_cons_of_neg (by simp [own first List.mem_cons_self node kept, apart])]
        exact ih once.2 others window later

theorem sure_binding : ∀ {windows : List DirectoryWindow},
    (windows.map DirectoryWindow.directory).Nodup →
    (∀ window ∈ windows, ∀ binding ∈ window.stable, binding.parent = window.directory) →
    ∀ window ∈ windows, ∀ name, (windows.flatMap DirectoryWindow.stable).find?
      (fun binding => binding.parent == window.directory && binding.name == name) =
        window.stable.find? fun binding => binding.name == name := by
  intro windows
  induction windows with
  | nil => intro _ _ window inside; cases inside
  | cons first rest ih =>
    intro once own window inside name
    rw [List.map_cons, List.nodup_cons] at once
    have others : ∀ window ∈ rest, ∀ binding ∈ window.stable, binding.parent = window.directory :=
      fun window there => own window (List.mem_cons_of_mem _ there)
    rw [List.flatMap_cons, List.find?_append]
    rcases List.mem_cons.mp inside with rfl | later
    · have none : (rest.flatMap DirectoryWindow.stable).find?
          (fun binding => binding.parent == window.directory && binding.name == name) = none := by
        rw [List.find?_eq_none]
        intro binding there
        obtain ⟨other, isIn, is⟩ := List.mem_flatMap.mp there
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro same
        exact absurd (List.mem_map.mpr ⟨other, isIn, (others other isIn binding is).symm.trans
          same⟩) once.1
      rw [none, Option.or_none]
      apply find_congr
      intro binding there
      simp only [own window List.mem_cons_self binding there, beq_self_eq_true, Bool.true_and]
    · have none : first.stable.find?
          (fun binding => binding.parent == window.directory && binding.name == name) = none := by
        rw [List.find?_eq_none]
        intro binding there
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro same
        exact absurd (List.mem_map.mpr ⟨window, later, same.symm.trans
          (own first List.mem_cons_self binding there)⟩) once.1
      rw [none, Option.none_or]
      exact ih once.2 others window later name

theorem sure_inodes_once : ∀ {files : List FileWindow}, (files.map FileWindow.inode).Nodup →
    (∀ window ∈ files, ∀ node, window.stable = some node → node.id = window.inode) →
    ((files.filterMap FileWindow.stable).map Inode.id).Nodup := by
  intro files
  induction files with
  | nil => intro _ _; exact List.nodup_nil
  | cons first rest ih =>
    intro once own
    rw [List.map_cons, List.nodup_cons] at once
    have others := ih once.2 fun window there => own window (List.mem_cons_of_mem _ there)
    rw [List.filterMap_cons]
    cases kept : first.stable with
    | none => exact others
    | some node =>
      dsimp only
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun twice => once.1 ?_, others⟩
      obtain ⟨other, there, same⟩ := List.mem_map.mp twice
      obtain ⟨window, isIn, is⟩ := List.mem_filterMap.mp there
      exact List.mem_map.mpr ⟨window, isIn, (own window (List.mem_cons_of_mem _ isIn) other
        is).symm.trans (same.trans (own first List.mem_cons_self node kept))⟩

theorem sure_names_once : ∀ {windows : List DirectoryWindow},
    (windows.map DirectoryWindow.directory).Nodup →
    (∀ window ∈ windows, (window.stable.map Binding.name).Nodup ∧
      ∀ binding ∈ window.stable, binding.parent = window.directory) →
    ((windows.flatMap DirectoryWindow.stable).map fun binding =>
      (binding.parent, binding.name)).Nodup := by
  intro windows
  induction windows with
  | nil => intro _ _; exact List.nodup_nil
  | cons first rest ih =>
    intro once own
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.flatMap_cons]
    refine append_once (finer_once (fun _ _ _ _ same => (Prod.mk.inj same).2)
      (own first List.mem_cons_self).1)
      (ih once.2 fun window there => own window (List.mem_cons_of_mem _ there)) ?_
    intro x there y here same
    obtain ⟨window, isIn, is⟩ := List.mem_flatMap.mp here
    have left := (own first List.mem_cons_self).2 x there
    have right := (own window (List.mem_cons_of_mem _ isIn)).2 y is
    exact once.1 (List.mem_map.mpr
      ⟨window, isIn, right.symm.trans ((Prod.mk.inj same).1.symm.trans left)⟩)

/-- What is on the disk for sure. -/
def sure (p : Persistence) : Image :=
  ⟨p.files.filterMap FileWindow.stable, p.directories.flatMap DirectoryWindow.stable⟩

theorem sure_distinct {p : Persistence} {next : Nat} (whole : Whole p next) : Distinct (sure p) :=
  ⟨sure_inodes_once whole.filesOnce fun window there => (whole.files window there).2,
    sure_names_once whole.directoriesOnce fun window there =>
      ⟨(whole.directories window there).2.once, (whole.directories window there).2.own⟩⟩

theorem sure_image {p : Persistence} {next : Nat} (whole : Whole p next) :
    CrashImage p (sure p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro window inside
    have found : (sure p).inode window.inode = window.stable :=
      sure_inode whole.filesOnce (fun window there => (whole.files window there).2) window inside
    rw [found]
    unfold FileCrashChoice
    split
    · rfl
    · cases kept : window.stable with
      | none => exact .inl ⟨rfl, rfl⟩
      | some node =>
        have own : node ∈ window.Values := by
          unfold FileWindow.Values
          rw [kept]
          exact List.mem_append.mpr (.inl List.mem_cons_self)
        exact .inr ⟨node, rfl, node, own, rfl, rfl, rfl, Nat.le_refl _,
          fun _ _ is => .inr ⟨node, own, is⟩⟩
  · intro node inside
    obtain ⟨window, there, is⟩ := List.mem_filterMap.mp inside
    exact ⟨window, there, ((whole.files window there).2 node is).symm⟩
  · intro window inside name
    refine ⟨window.stable, List.mem_cons_self, ?_⟩
    unfold Image.binding sure
    dsimp only
    rw [sure_binding whole.directoriesOnce (fun window there =>
      (whole.directories window there).2.own) window inside name]
  · intro binding inside
    obtain ⟨window, there, is⟩ := List.mem_flatMap.mp inside
    exact ⟨window, there, ((whole.directories window there).2.own binding is).symm⟩
  · simp only [SelectorCrashChoice, whole.unselected, ↓reduceIte]

/-- A power loss always leaves a disk to start with. -/
theorem powerLoss_some {k : Kernel} (whole : Whole k.disk k.next) : ∃ next, PowerLoss k next :=
  ⟨_, sure k.disk, sure_image whole, sure_distinct whole, rfl⟩

/-- Whatever a power loss leaves is sound: the calls after it + the next power loss find what they
need. -/
theorem powerLoss_whole {k next : Kernel} (whole : Whole k.disk k.next)
    (lost : PowerLoss k next) : Whole next.disk next.next := by
  obtain ⟨image, crash, distinct, rfl⟩ := lost
  refine started_whole _ _ distinct ?_ ?_ ?_
  · intro node inside
    obtain ⟨window, there, same⟩ := crash.2.1 node inside
    exact same ▸ (whole.files window there).1
  · intro binding inside
    obtain ⟨window, there, same⟩ := crash.2.2.2.1 binding inside
    obtain ⟨version, is, found⟩ := crash.2.2.1 window there binding.name
    rw [same, binding_of_mem distinct inside] at found
    obtain ⟨other, isIn, number⟩ := Option.map_eq_some_iff.mp found.symm
    exact number ▸ (whole.directories window there).2.known version is other
      (List.mem_of_find?_eq_some isIn)
  · intro binding inside
    obtain ⟨window, there, same⟩ := crash.2.2.2.1 binding inside
    exact same ▸ (whole.directories window there).1

end Losses

section Witness

def runs (k : Kernel) (trace : List (Call × Reply)) : List Kernel :=
  trace.foldl (fun reached step => reached.flatMap fun k => after k step.1 step.2) [k]

def empty : Kernel :=
  started 0 1 2 ⟨[⟨0, 1, .directory, []⟩, ⟨1, 1, .directory, []⟩], [⟨0, "store", 1⟩]⟩

theorem empty_whole : Whole empty.disk empty.next :=
  started_whole 0 1 ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)

/-- A publication in outline, no trace of the store's own program: a file written, sealed, named,
its name sealed, read back; one short write, one interrupted barrier, one failed close. -/
def publish : List (Call × Reply) := [(.openParent, .opened 3),
  (.openAt 3 "store" .directory, .opened 4), (.stat 4, .facts ⟨.directory, 1, 4096⟩),
  (.createFile 4 ".t", .opened 5), (.write 5 [7, 8], .wrote 1), (.write 5 [8], .wrote 1),
  (.sync 5, .errno 4), (.sync 5, .done), (.close 5, .done), (.renameNew 4 ".t" "o", .done),
  (.sync 4, .done), (.openAt 4 "o" .read, .opened 5), (.read 5 9, .bytes [7, 8]),
  (.read 5 9, .bytes []), (.close 5, .errno 5)]

/-- The text accepts it, and leaves one state: bytes + name sealed. -/
theorem publish_safe : (runs empty publish).map (fun k =>
      (k.disk.files.filter fun window => window.inode == 2,
        k.disk.directories.filter fun window => window.directory == 1, k.honest)) =
    [([⟨2, some ⟨2, 1, .regular, [7, 8]⟩, []⟩], [⟨1, [⟨1, "o", 2⟩], []⟩], true)] := by decide

/-- Bytes that are not the file's, an end that skips a barrier: refused | not sealed. -/
theorem publish_refuses : runs empty (publish.take 12 ++ [(.read 5 9, .bytes [7, 9])]) = [] ∧
    (runs empty (publish.take 6 ++ (publish.drop 8).take 3)).all (fun k =>
      (k.disk.files.filter fun window => window.inode == 2).all fun window =>
        window.pending ≠ []) = true := by decide

/-- A write that failed: none, one or both of its bytes are in the file; where one is, the barrier
that the write ended in failed. 0 is no error number. -/
theorem write_fails : (after ((runs empty (publish.take 4)).head?.getD empty) (.write 5 [7, 8])
      (.errno 5)).map (fun k => (k.node 5 |>.map Inode.bytes, k.honest)) =
      [(some [], true), (some [7], false), (some [7, 8], false)] ∧
    after empty (.random 1) (.errno 0) = [] := by decide

end Witness

#print axioms after_steps
#print axioms put_after
#print axioms started_whole
#print axioms started_safe
#print axioms started_image
#print axioms powerLoss_some
#print axioms powerLoss_whole
#print axioms publish_safe
#print axioms publish_refuses
#print axioms write_fails

end FvapiProof.Store.NativeKernel
