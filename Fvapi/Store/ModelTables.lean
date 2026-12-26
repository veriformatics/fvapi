import Fvapi.Store.Fixture
import Fvapi.Store.ModelTablesList

/-! Store walks SW-N22: the model image as keyed tables. Each frozen list (`Persistence`'s live
inodes + bindings, file + directory windows) = a map from its first-match key to that key's entries,
each stamped from one clock in write order; frozen filter-all + snoc = one insert of a singleton at
the clock. A key's list keeps every frozen entry, so an imported or crash-installed value with
duplicate keys stays exact; machine steps keep singletons. A directory's live names = one persistent
root per parent; a namespace change point-edits it and pushes that root as one `Hist` version
(shared, never copied). `project` = the frozen value (stamp order): proofs + charged diagnostics. -/
namespace Fvapi.Store.ModelTables

open Std

/-- name → entries `(inode, stamp)`, stamp ascending. -/
abbrev NameMap := TreeMap String (List (Nat × Nat)) compare

structure FileSlot where
  stable : Option Inode
  pending : Hist Inode
  deriving Repr

structure DirSlot where
  stable : NameMap
  pending : Hist NameMap
  deriving Repr

structure Core where
  inodes : TreeMap Nat (List (Inode × Nat)) compare
  names : TreeMap Nat NameMap compare
  files : TreeMap Nat (List (FileSlot × Nat)) compare
  directories : TreeMap Nat (List (DirSlot × Nat)) compare
  selector : SelectorWindow
  root : Nat
  parent : Nat
  lock : Nat
  clock : Nat
  deriving Repr

/-- The first frozen entry of a key = the head of its list. -/
@[inline] def head? {α : Type} : Option (List (α × Nat)) → Option α
  | some ((value, _) :: _) => some value
  | _ => none

def NameMap.lookup (m : NameMap) (name : String) : Option Nat := head? m[name]?

/-- A live inode bucket's byte length (every entry; SW-N24 caches it per key). -/
def bucketBytes (l : List (Inode × Nat)) : Nat := (l.map (·.1.bytes.size)).sum

/-- A bucket's entry count, absent = 0 (one lookup; no OLD payload read). -/
def bucketLength {β : Type} (m : TreeMap Nat (List (β × Nat)) compare) (k : Nat) : Nat :=
  (m[k]?.map List.length).getD 0

/-- `replaceBinding` on one parent's root: erase, or the key's entries := one at `stamp`. -/
def NameMap.edit (m : NameMap) (name : String) (inode : Option Nat) (stamp : Nat) : NameMap :=
  match inode with
  | none => m.erase name
  | some id => m.insert name [(id, stamp)]

/-- Every live binding, keyed by `(parent, name)`. -/
def nameEntries (names : TreeMap Nat NameMap compare) : List (((Nat × String) × Nat) × Nat) :=
  names.toList.flatMap fun kv => (entries kv.2).map fun x => (((kv.1, x.1.1), x.1.2), x.2)

/-- A version root: stamps distinct, each name's entries ascending. -/
structure VersionWF (m : NameMap) : Prop where
  distinct : Distinct (entries m)
  ascending : ∀ (n : String) (l : List (Nat × Nat)), m[n]? = some l → Strict l

namespace Core

def inode (t : Core) (id : Nat) : Option Inode := head? t.inodes[id]?

def nameMap (t : Core) (parent : Nat) : NameMap := t.names[parent]?.getD {}

def binding (t : Core) (parent : Nat) (name : String) : Option Nat :=
  (t.nameMap parent).lookup name

def fileWindow? (t : Core) (inode : Nat) : Option FileSlot := head? t.files[inode]?

def directoryWindow? (t : Core) (directory : Nat) : Option DirSlot :=
  head? t.directories[directory]?

def sealed (t : Core) (directory : Nat) : Bool :=
  (t.directoryWindow? directory).any fun window => window.pending.isEmpty

/-- Some live binding under `directory` names inode `id` (every entry, not heads alone). -/
def boundUnder (t : Core) (directory id : Nat) : Bool :=
  (t.nameMap directory).foldl (fun found _ entries => found || entries.any fun e => e.1 == id) false

/-- One window under `stabilizedDirectories`. -/
def stabilize (t : Core) (directory id : Nat) (slot : FileSlot) : FileSlot :=
  match t.inode id with
  | some node =>
    if node.kind == .directory && (node.id == directory || t.boundUnder directory node.id) then
      ⟨some node, Hist.empty⟩
    else slot
  | none => slot

/-- `stabilizedDirectories`: every file window, its stamp kept (N23 owns this traversal). -/
def stabilized (t : Core) (directory : Nat) : TreeMap Nat (List (FileSlot × Nat)) compare :=
  t.files.map fun id slots => slots.map fun e => (t.stabilize directory id e.1, e.2)

/-- `Persistence.step` arm by arm: the same guards in the same order, the same errors. -/
def step (t : Core) (op : PersistenceOp) : Except Error Core := do
  let c := t.clock
  match op with
  | .mutate node =>
    let old ← require (t.fileWindow? node.id)
    return { t with
      inodes := t.inodes.insert node.id [(node, c)]
      files := t.files.insert node.id [({ old with pending := old.pending.pushMany [node] }, c)]
      clock := c + 1 }
  | .create node =>
    if (t.inode node.id).isSome || (t.fileWindow? node.id).isSome then throw .invalid
    return { t with
      inodes := t.inodes.insert node.id [(node, c)]
      files := t.files.insert node.id [(⟨none, Hist.empty.pushMany [node]⟩, c)]
      clock := c + 1 }
  | .syncFile inode =>
    let node ← require (t.inode inode)
    if !(t.fileWindow? inode).isSome then throw .invalid
    return { t with
      files := t.files.insert inode [(⟨some node, Hist.empty⟩, c)]
      clock := c + 1 }
  | .namespace parent name inode =>
    let window ← require (t.directoryWindow? parent)
    if parent == t.root && name == "CURRENT" && t.selector.initialized then throw .invalid
    let root := (t.nameMap parent).edit name inode c
    return { t with
      names := t.names.insert parent root
      directories := t.directories.insert parent
        [({ window with pending := window.pending.pushMany [root] }, c)]
      clock := c + 1 }
  | .syncDirectory directory =>
    let _ ← require (t.directoryWindow? directory)
    return { t with
      files := t.stabilized directory
      directories := t.directories.insert directory [(⟨t.nameMap directory, Hist.empty⟩, c)]
      clock := c + 1 }
  | .createDirectory directory =>
    if (t.directoryWindow? directory).isSome then throw .invalid
    return { t with
      directories := t.directories.insert directory [(⟨{}, Hist.empty⟩, c)]
      clock := c + 1 }
  | .replaceCurrent selected temporary =>
    if !t.selector.initialized || t.selector.replacement.isSome || temporary == "CURRENT" ||
        t.binding t.root temporary != some selected.inode then throw .invalid
    let window ← require (t.directoryWindow? t.root)
    let root := ((t.nameMap t.root).edit temporary none c).edit "CURRENT" (some selected.inode) c
    return { t with
      names := t.names.insert t.root root
      directories := t.directories.insert t.root
        [({ window with pending := window.pending.pushMany [root] }, c)]
      selector := { t.selector with
        replacement := some selected
        renamed := true
        rootBarrier := false }
      clock := c + 1 }
  | .sealRoot =>
    if !t.sealed t.root then throw .invalid
    return { t with selector := ⟨t.selector.initialized,
      t.selector.replacement.or t.selector.durable, none, false, true⟩ }
  | .initialize selected =>
    if t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root || !t.sealed t.parent then throw .invalid
    return { t with selector := ⟨true, some selected, none, false, true⟩ }
  | .adopt selected =>
    if !t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root then throw .invalid
    return { t with selector := ⟨true, some selected, none, false, true⟩ }

/-- `files.length + directories.length` of the frozen value: every entry counts (the reference
the SW-N24 caches equal; `Tables.windowCount` reads the caches). -/
def windowCount (t : Core) : Nat :=
  keyedTotal (fun _ (l : List (FileSlot × Nat)) => l.length) t.files +
    keyedTotal (fun _ (l : List (DirSlot × Nat)) => l.length) t.directories

/-- `(live.inodes.map (·.bytes.size)).sum` of the frozen value (the reference the SW-N24 cache
equals; `Tables.liveBytes` reads the cache). -/
def liveBytes (t : Core) : Nat := keyedTotal (fun _ l => bucketBytes l) t.inodes

/-- One version of `directory`: its bindings in stamp order. -/
def version (directory : Nat) (m : NameMap) : List Binding :=
  (sortE (entries m)).map fun x => ⟨directory, x.1.1, x.1.2⟩

/-- A live binding entry's frozen value. -/
def bindingValue (x : ((Nat × String) × Nat) × Nat) : Binding := ⟨x.1.1.1, x.1.1.2, x.1.2⟩

/-- A file window entry's frozen value. -/
def fileValue (x : (Nat × FileSlot) × Nat) : FileWindow :=
  ⟨x.1.1, x.1.2.stable, x.1.2.pending.map id⟩

/-- A directory window entry's frozen value. -/
def directoryValue (x : (Nat × DirSlot) × Nat) : DirectoryWindow :=
  ⟨x.1.1, version x.1.1 x.1.2.stable, x.1.2.pending.map (version x.1.1)⟩

/-- The frozen value: each list in stamp order. Proofs + charged diagnostics alone. -/
def project (t : Core) : Persistence :=
  { live := ⟨(sortE (entries t.inodes)).map (·.1.2), (sortE (nameEntries t.names)).map bindingValue⟩
    files := (sortE (entries t.files)).map fileValue
    directories := (sortE (entries t.directories)).map directoryValue
    selector := t.selector
    root := t.root
    parent := t.parent
    lock := t.lock }

/-- One version as a root: bindings stamped by position, grouped by name. -/
def versionRoot (bindings : List Binding) : NameMap :=
  group (bindings.zipIdx.map fun e => (e.1.name, (e.1.inode, e.2)))

/-- The tables whose projection is `p` (fresh, import, admitted crash install). -/
def ofPersistence (p : Persistence) : Core :=
  { inodes := group (p.live.inodes.zipIdx.map fun e => (e.1.id, (e.1, e.2)))
    names := (group (p.live.bindings.zipIdx.map fun e =>
      (e.1.parent, (e.1.name, (e.1.inode, e.2))))).map fun _ entries => group entries
    files := group (p.files.zipIdx.map fun e =>
      (e.1.inode, ((⟨e.1.stable, Hist.ofList e.1.pending⟩ : FileSlot), e.2)))
    directories := group (p.directories.zipIdx.map fun e =>
      (e.1.directory, ((⟨versionRoot e.1.stable,
        Hist.ofList (e.1.pending.map versionRoot)⟩ : DirSlot), e.2)))
    selector := p.selector
    root := p.root
    parent := p.parent
    lock := p.lock
    clock := p.live.inodes.length + p.live.bindings.length + p.files.length +
      p.directories.length }

/-- The shape `project` needs (stamps distinct + ascending per key + below the clock, inode entries
keyed by their id); kept by every `step`. -/
structure WF (t : Core) : Prop where
  inodes : MapWF t.inodes t.clock
  ids : ∀ (k : Nat) (l : List (Inode × Nat)), t.inodes[k]? = some l → ∀ e ∈ l, e.1.id = k
  names : Distinct (nameEntries t.names)
  namesBelow : ∀ x ∈ nameEntries t.names, x.2 < t.clock
  roots : ∀ (p : Nat) (m : NameMap), t.names[p]? = some m → VersionWF m
  files : MapWF t.files t.clock
  directories : MapWF t.directories t.clock
  versions : ∀ (d : Nat) (l : List (DirSlot × Nat)), t.directories[d]? = some l →
    ∀ e ∈ l, VersionWF e.1.stable ∧ ∀ v ∈ e.1.pending, VersionWF v

end Core

end Fvapi.Store.ModelTables

namespace Fvapi.Store.ModelTables

open Std

theorem Hist.mem_pushMany_one {α : Type} {h : Hist α} {x v : α} :
    v ∈ h.pushMany [x] ↔ v = x ∨ v ∈ h := by
  show v ∈ (h.pushMany [x]).newest ↔ v = x ∨ v ∈ h.newest
  simp [Hist.pushMany, List.reverseAux]

theorem Hist.not_mem_empty {α : Type} {v : α} : ¬ v ∈ (Hist.empty : Hist α) := by
  show ¬ v ∈ ([] : List α)
  exact List.not_mem_nil

/-- A binding entry tagged with its parent. -/
abbrev tagP (p : Nat) (x : (String × Nat) × Nat) : ((Nat × String) × Nat) × Nat :=
  (((p, x.1.1), x.1.2), x.2)

theorem nameEntries_eq (names : TreeMap Nat NameMap compare) :
    nameEntries names = flatWith (fun p (m : NameMap) => (entries m).map (tagP p)) names := rfl

theorem tagP_keyed : ∀ (p : Nat) (m : NameMap) (y : ((Nat × String) × Nat) × Nat),
    y ∈ (entries m).map (tagP p) → y.1.1.1 = p := by
  intro p m y inside
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp inside
  rfl

theorem names_insert_perm (names : TreeMap Nat NameMap compare) (p : Nat) (m : NameMap) :
    (nameEntries (names.insert p m)).Perm
      ((nameEntries names).filter (fun y => (y.1.1.1 == p) == false) ++ (entries m).map (tagP p)) :=
  flatWith_insert_perm (fun p (m : NameMap) => (entries m).map (tagP p))
    (fun y : ((Nat × String) × Nat) × Nat => y.1.1.1) tagP_keyed names p m

theorem names_split (names : TreeMap Nat NameMap compare) (p : Nat) :
    (nameEntries names).Perm
      ((nameEntries names).filter (fun y => (y.1.1.1 == p) == false) ++
        (entries (names[p]?.getD {})).map (tagP p)) := by
  rw [nameEntries_eq]
  have := flatWith_split (fun p (m : NameMap) => (entries m).map (tagP p))
    (fun y : ((Nat × String) × Nat) × Nat => y.1.1.1) tagP_keyed names p
  cases found : names[p]? with
  | none => simpa [found, entries_empty] using this
  | some m => simpa [found] using this

/-- An edited root = the old entries without the name, then the new one. -/
theorem entries_edit (m : NameMap) (n : String) (inode : Option Nat) (c : Nat) :
    (entries (m.edit n inode c)).Perm
      ((entries m).filter (fun x => !(x.1.1 == n)) ++ inode.toList.map fun id => ((n, id), c)) := by
  cases inode with
  | none => simpa [NameMap.edit] using entries_erase_perm m n
  | some id => simpa [NameMap.edit] using entries_insert_perm m n [(id, c)]

theorem edit_get (m : NameMap) (n n' : String) (inode : Option Nat) (c : Nat) :
    (m.edit n inode c)[n']? = if n = n' then inode.map fun id => [(id, c)] else m[n']? := by
  cases inode with
  | none =>
    simp only [NameMap.edit, TreeMap.getElem?_erase, Option.map_none]
    by_cases same : n = n'
    · subst same; simp [ReflCmp.compare_self]
    · have ne : ¬ compare n n' = .eq := fun h => same (LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp [ne, same]
  | some id =>
    simp only [NameMap.edit, TreeMap.getElem?_insert, Option.map_some]
    by_cases same : n = n'
    · subst same; simp [ReflCmp.compare_self]
    · have ne : ¬ compare n n' = .eq := fun h => same (LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp [ne, same]

theorem VersionWF.empty : VersionWF ({} : NameMap) :=
  ⟨by rw [entries_empty]; exact List.Pairwise.nil, fun n l found => by
    rw [TreeMap.getElem?_emptyc] at found; cases found⟩

/-- An edit at a stamp above the root's keeps the root's shape. -/
theorem VersionWF.edit {m : NameMap} (h : VersionWF m) {c : Nat} (below : ∀ x ∈ entries m, x.2 < c)
    (n : String) (inode : Option Nat) : VersionWF (m.edit n inode c) := by
  refine ⟨?_, ?_⟩
  · refine Distinct.perm (entries_edit m n inode c).symm (List.pairwise_append.mpr
      ⟨List.Pairwise.sublist List.filter_sublist h.distinct, ?_, ?_⟩)
    · cases inode <;> simp
    · intro a a_in b b_in
      cases inode with
      | none => simp at b_in
      | some id =>
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at b_in
        subst b_in
        exact Nat.ne_of_lt (below a (List.mem_filter.mp a_in).1)
  · intro n' l found
    rw [edit_get] at found
    split at found
    · cases inode with
      | none => cases found
      | some id =>
        simp only [Option.map_some, Option.some.injEq] at found
        subst found
        exact List.pairwise_singleton _ _
    · exact h.ascending n' l found

theorem edit_below {m : NameMap} {c : Nat} (below : ∀ x ∈ entries m, x.2 < c) (n : String)
    (inode : Option Nat) : ∀ x ∈ entries (m.edit n inode c), x.2 < c + 1 := by
  intro x inside
  rcases List.mem_append.mp ((entries_edit m n inode c).mem_iff.mp inside) with old | new
  · exact Nat.lt_succ_of_lt (below x (List.mem_filter.mp old).1)
  · cases inode with
    | none => simp at new
    | some id =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at new
      subst new
      exact Nat.lt_succ_self c

theorem edit_none_sub (m : NameMap) (n : String) (c : Nat) :
    ∀ x ∈ entries (m.edit n none c), x ∈ entries m := by
  intro x inside
  have := (entries_edit m n none c).mem_iff.mp inside
  simp only [Option.toList_none, List.map_nil, List.append_nil] at this
  exact (List.mem_filter.mp this).1

/-- A parent's root replaced by one with old entries `S` + at most one new entry at the clock. -/
theorem names_replace {names : TreeMap Nat NameMap compare} {p : Nat} {m' : NameMap} {c : Nat}
    (d : Distinct (nameEntries names)) (below : ∀ x ∈ nameEntries names, x.2 < c)
    (S news : List ((String × Nat) × Nat)) (perm : (entries m').Perm (S ++ news))
    (sub : S.Sublist (entries (names[p]?.getD {}))) (fresh : ∀ x ∈ news, x.2 = c)
    (single : news.length ≤ 1) :
    Distinct (nameEntries (names.insert p m')) ∧
      ∀ x ∈ nameEntries (names.insert p m'), x.2 < c + 1 := by
  let A := (nameEntries names).filter (fun y => (y.1.1.1 == p) == false)
  have split := names_split names p
  have old : ∀ x ∈ A ++ S.map (tagP p), x ∈ nameEntries names := by
    intro x inside
    rcases List.mem_append.mp inside with a | s'
    · exact (List.mem_filter.mp a).1
    · refine split.mem_iff.mpr (List.mem_append_right _ ?_)
      obtain ⟨y, y_in, rfl⟩ := List.mem_map.mp s'
      exact List.mem_map.mpr ⟨y, sub.subset y_in, rfl⟩
  have dOld : Distinct (A ++ S.map (tagP p)) := by
    have dSplit : Distinct (A ++ (entries (names[p]?.getD {})).map (tagP p)) := d.perm split
    exact List.Pairwise.sublist ((sub.map _).append_left A) dSplit
  have p' : (nameEntries (names.insert p m')).Perm
      ((A ++ S.map (tagP p)) ++ news.map (tagP p)) := by
    refine (names_insert_perm names p m').trans ?_
    rw [List.append_assoc, ← List.map_append]
    exact (perm.map _).append_left A
  constructor
  · refine Distinct.perm p'.symm (List.pairwise_append.mpr ⟨dOld, ?_, ?_⟩)
    · match news, single with
      | [], _ => exact List.Pairwise.nil
      | [_], _ => exact List.pairwise_singleton _ _
    · intro a a_in b b_in
      obtain ⟨y, y_in, rfl⟩ := List.mem_map.mp b_in
      have := below a (old a a_in)
      rw [show (tagP p y).2 = y.2 from rfl, fresh y y_in]
      exact Nat.ne_of_lt this
  · intro x inside
    rcases List.mem_append.mp (p'.mem_iff.mp inside) with o | n
    · exact Nat.lt_succ_of_lt (below x (old x o))
    · obtain ⟨y, y_in, rfl⟩ := List.mem_map.mp n
      rw [show (tagP p y).2 = y.2 from rfl, fresh y y_in]
      exact Nat.lt_succ_self c

namespace Core

theorem root_below {t : Core} (h : t.WF) (p : Nat) :
    ∀ x ∈ entries (t.nameMap p), x.2 < t.clock := by
  intro x inside
  have mem : tagP p x ∈ nameEntries t.names :=
    (names_split t.names p).mem_iff.mpr
      (List.mem_append_right _ (List.mem_map.mpr ⟨x, inside, rfl⟩))
  exact h.namesBelow _ mem

theorem root_wf {t : Core} (h : t.WF) (p : Nat) : VersionWF (t.nameMap p) := by
  unfold nameMap
  cases found : t.names[p]? with
  | none => exact VersionWF.empty
  | some m => exact h.roots p m found

theorem WF.putNode {t : Core} (h : t.WF) (node : Inode) (slot : FileSlot) :
    ({ t with
      inodes := t.inodes.insert node.id [(node, t.clock)]
      files := t.files.insert node.id [(slot, t.clock)]
      clock := t.clock + 1 } : Core).WF where
  inodes := h.inodes.insert node.id node
  ids := by
    intro k l found
    rw [TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      cases found
      intro e e_in
      rw [List.mem_singleton] at e_in
      subst e_in
      exact LawfulEqCmp.compare_eq_iff_eq.mp same
    · exact h.ids k l found
  names := h.names
  namesBelow := fun x inside => Nat.lt_succ_of_lt (h.namesBelow x inside)
  roots := h.roots
  files := h.files.insert node.id slot
  directories := h.directories.raise (Nat.le_succ _)
  versions := h.versions

theorem WF.putFile {t : Core} (h : t.WF) (id : Nat) (slot : FileSlot) :
    ({ t with
      files := t.files.insert id [(slot, t.clock)]
      clock := t.clock + 1 } : Core).WF where
  inodes := h.inodes.raise (Nat.le_succ _)
  ids := h.ids
  names := h.names
  namesBelow := fun x inside => Nat.lt_succ_of_lt (h.namesBelow x inside)
  roots := h.roots
  files := h.files.insert id slot
  directories := h.directories.raise (Nat.le_succ _)
  versions := h.versions

theorem WF.putRoot {t : Core} (h : t.WF) (p : Nat) (root : NameMap) (window : DirSlot)
    (stableWF : VersionWF window.stable) (pendingWF : ∀ v ∈ window.pending, VersionWF v)
    (S news : List ((String × Nat) × Nat)) (perm : (entries root).Perm (S ++ news))
    (sub : S.Sublist (entries (t.nameMap p))) (fresh : ∀ x ∈ news, x.2 = t.clock)
    (single : news.length ≤ 1) (rootWF : VersionWF root) :
    ({ t with
      names := t.names.insert p root
      directories := t.directories.insert p
        [({ window with pending := window.pending.pushMany [root] }, t.clock)]
      clock := t.clock + 1 } : Core).WF := by
  have rep := names_replace h.names h.namesBelow S news perm sub fresh single
  refine ⟨h.inodes.raise (Nat.le_succ _), h.ids, rep.1, rep.2, ?_,
    h.files.raise (Nat.le_succ _), h.directories.insert p _, ?_⟩
  · intro q m found
    rw [TreeMap.getElem?_insert] at found
    split at found
    · cases found
      exact rootWF
    · exact h.roots q m found
  · intro d l found e e_in
    rw [TreeMap.getElem?_insert] at found
    split at found
    · cases found
      rw [List.mem_singleton] at e_in
      subst e_in
      refine ⟨stableWF, fun v v_in => ?_⟩
      rcases Hist.mem_pushMany_one.mp v_in with same | old
      · subst same
        exact rootWF
      · exact pendingWF v old
    · exact h.versions d l found e e_in

theorem WF.syncDir {t : Core} (h : t.WF) (d : Nat) :
    ({ t with
      files := t.stabilized d
      directories := t.directories.insert d [(⟨t.nameMap d, Hist.empty⟩, t.clock)]
      clock := t.clock + 1 } : Core).WF := by
  refine ⟨h.inodes.raise (Nat.le_succ _), h.ids, h.names,
    fun x inside => Nat.lt_succ_of_lt (h.namesBelow x inside), h.roots,
    (h.files.map (t.stabilize d)).raise (Nat.le_succ _), h.directories.insert d _, ?_⟩
  intro d' l found e e_in
  rw [TreeMap.getElem?_insert] at found
  split at found
  · cases found
    rw [List.mem_singleton] at e_in
    subst e_in
    exact ⟨root_wf h d, fun v v_in => absurd v_in Hist.not_mem_empty⟩
  · exact h.versions d' l found e e_in

theorem WF.newDir {t : Core} (h : t.WF) (d : Nat) :
    ({ t with
      directories := t.directories.insert d [(⟨{}, Hist.empty⟩, t.clock)]
      clock := t.clock + 1 } : Core).WF := by
  refine ⟨h.inodes.raise (Nat.le_succ _), h.ids, h.names,
    fun x inside => Nat.lt_succ_of_lt (h.namesBelow x inside), h.roots,
    h.files.raise (Nat.le_succ _), h.directories.insert d _, ?_⟩
  intro d' l found e e_in
  rw [TreeMap.getElem?_insert] at found
  split at found
  · cases found
    rw [List.mem_singleton] at e_in
    subst e_in
    exact ⟨VersionWF.empty, fun v v_in => absurd v_in Hist.not_mem_empty⟩
  · exact h.versions d' l found e e_in

theorem WF.select {t : Core} (h : t.WF) (s : SelectorWindow) :
    ({ t with selector := s } : Core).WF :=
  ⟨h.inodes, h.ids, h.names, h.namesBelow, h.roots, h.files, h.directories, h.versions⟩

/-- The head window of a directory key is one of its entries. -/
theorem directoryWindow_mem {t : Core} {d : Nat} {w : DirSlot}
    (found : t.directoryWindow? d = some w) :
    ∃ l, t.directories[d]? = some l ∧ ∃ s, (w, s) ∈ l := by
  unfold directoryWindow? head? at found
  split at found
  · rename_i l' rest heq
    cases found
    exact ⟨_, heq, _, List.mem_cons_self ..⟩
  · cases found

theorem window_wf {t : Core} (h : t.WF) {d : Nat} {w : DirSlot}
    (found : t.directoryWindow? d = some w) :
    VersionWF w.stable ∧ ∀ v ∈ w.pending, VersionWF v := by
  obtain ⟨l, found', s, inside⟩ := directoryWindow_mem found
  exact h.versions d l found' (w, s) inside

theorem step_wf {t t' : Core} {op : PersistenceOp} (h : t.WF) (ran : t.step op = .ok t') :
    t'.WF := by
  unfold step at ran
  cases op with
  | mutate node =>
    cases hw : t.fileWindow? node.id with
    | none => simp [hw, require, bind, Except.bind] at ran
    | some old =>
      simp only [hw, require, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact h.putNode node _
  | create node =>
    cases hc : ((t.inode node.id).isSome || (t.fileWindow? node.id).isSome)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact h.putNode node _
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | syncFile inode =>
    cases hn : t.inode inode with
    | none => simp [hn, require, bind, Except.bind] at ran
    | some node =>
      cases hc : !(t.fileWindow? inode).isSome
      · simp only [hn, hc, require, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at ran
        subst ran
        exact h.putFile inode _
      · simp [hn, hc, require, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | «namespace» parent name inode =>
    cases hw : t.directoryWindow? parent with
    | none => simp [hw, require, bind, Except.bind] at ran
    | some window =>
      cases hc : (parent == t.root && name == "CURRENT" && t.selector.initialized)
      · simp only [hw, hc, require, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at ran
        subst ran
        have ww := window_wf h hw
        refine h.putRoot parent _ window ww.1 ww.2 _ _ (entries_edit _ name inode t.clock)
          List.filter_sublist ?_ ?_ ((root_wf h parent).edit (root_below h parent) name inode)
        · intro x inside
          cases inode with
          | none => simp at inside
          | some id =>
            simp only [Option.toList_some, List.map_cons, List.map_nil,
              List.mem_singleton] at inside
            subst inside
            rfl
        · cases inode <;> simp
      · simp [hw, hc, require, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | syncDirectory directory =>
    cases hw : t.directoryWindow? directory with
    | none => simp [hw, require, bind, Except.bind] at ran
    | some window =>
      simp only [hw, require, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact h.syncDir directory
  | createDirectory directory =>
    cases hc : (t.directoryWindow? directory).isSome
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact h.newDir directory
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | replaceCurrent selected temporary =>
    cases hc : (!t.selector.initialized || t.selector.replacement.isSome ||
        temporary == "CURRENT" || t.binding t.root temporary != some selected.inode)
    · cases hw : t.directoryWindow? t.root with
      | none => simp [hw, hc, require, bind, Except.bind] at ran
      | some window =>
        simp only [hw, hc, require, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at ran
        subst ran
        have ww := window_wf h hw
        let R := t.nameMap t.root
        let R1 := R.edit temporary none t.clock
        have p1 := entries_edit R temporary none t.clock
        simp only [Option.toList_none, List.map_nil, List.append_nil] at p1
        have p2 := entries_edit R1 "CURRENT" (some selected.inode) t.clock
        simp only [Option.toList_some, List.map_cons, List.map_nil] at p2
        have below1 : ∀ x ∈ entries R1, x.2 < t.clock := fun x inside =>
          root_below h t.root x (edit_none_sub R temporary t.clock x inside)
        have wf1 : VersionWF R1 := (root_wf h t.root).edit (root_below h t.root) temporary none
        refine (h.putRoot t.root _ window ww.1 ww.2
          (((entries R).filter fun x => !(x.1.1 == temporary)).filter
            fun x => !(x.1.1 == "CURRENT"))
          [(("CURRENT", selected.inode), t.clock)]
          (p2.trans ((p1.filter _).append_right _))
          (List.filter_sublist.trans List.filter_sublist) ?_ (by simp)
          (wf1.edit below1 "CURRENT" (some selected.inode))).select _
        intro x inside
        rw [List.mem_singleton] at inside
        subst inside
        rfl
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | sealRoot =>
    cases hc : !t.sealed t.root
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact h.select _
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | «initialize» selected =>
    cases hc : (t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root || !t.sealed t.parent)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact h.select _
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | adopt selected =>
    cases hc : (!t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact h.select _
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran

theorem entries_group_perm {κ β : Type} {cmp : κ → κ → Ordering} [TransCmp cmp] [BEq κ]
    [LawfulBEq κ] [LawfulBEqCmp cmp] [LawfulEqCmp cmp] (xs : List (κ × (β × Nat))) :
    (entries (group (cmp := cmp) xs)).Perm (tagged xs) := by
  have := perm_group (cmp := cmp) xs {}
  rwa [entries_empty, List.nil_append] at this

/-- Position-stamped entries are strict and below their list's length. -/
theorem zipIdx_tagged {α κ β : Type} (xs : List α) (key : α → κ) (val : α → β) :
    Strict (tagged (xs.zipIdx.map fun e => (key e.1, (val e.1, e.2)))) ∧
      ∀ x ∈ xs.zipIdx.map (fun e => (key e.1, (val e.1, e.2))), x.2.2 < xs.length := by
  constructor
  · unfold Strict tagged
    rw [List.map_map]
    exact List.pairwise_map.mpr ((zipIdx_strict xs 0).imp id)
  · intro x inside
    obtain ⟨e, e_in, rfl⟩ := List.mem_map.mp inside
    have := zipIdx_below xs 0 e e_in
    simpa using this

theorem VersionWF.ofGroup {xs : List (String × (Nat × Nat))} (s : Strict (tagged xs)) {c : Nat}
    (below : ∀ x ∈ xs, x.2.2 < c) : VersionWF (group xs) :=
  have h := MapWF.grouped (cmp := compare) s below
  ⟨h.distinct, h.ascending⟩

theorem versionRoot_wf (bs : List Binding) : VersionWF (versionRoot bs) :=
  VersionWF.ofGroup (zipIdx_tagged bs (·.name) (·.inode)).1 (zipIdx_tagged bs (·.name) (·.inode)).2

/-- The entries a grouped key holds = that key's inputs, in order. -/
theorem group_mem {κ α : Type} {cmp : κ → κ → Ordering} [TransCmp cmp] [BEq κ] [LawfulBEq κ]
    [LawfulEqCmp cmp] {xs : List (κ × α)} {k : κ} {l : List α}
    (found : (group (cmp := cmp) xs)[k]? = some l) :
    l = (xs.filter fun kv => kv.1 == k).map Prod.snd := by
  rw [group_get] at found
  cases rest : ((xs.filter fun kv => kv.1 == k).map Prod.snd) with
  | nil => rw [rest] at found; cases found
  | cons e es =>
    rw [rest] at found
    simp only [appendAt, Option.some.injEq] at found
    exact found.symm

theorem nameEntries_map_group (M : TreeMap Nat (List (String × (Nat × Nat))) compare) :
    nameEntries (M.map fun _ es => group es) =
      flatWith (fun p (es : List (String × (Nat × Nat))) =>
        (entries (group (cmp := compare) es)).map (tagP p)) M := by
  unfold nameEntries flatWith
  rw [TreeMap.toList_map, List.flatMap_map]

/-- The live bindings `ofPersistence` builds, position-stamped and keyed by `(parent, name)`. -/
def bindingStamps (p : Persistence) : List (((Nat × String) × Nat) × Nat) :=
  p.live.bindings.zipIdx.map fun e => (((e.1.parent, e.1.name), e.1.inode), e.2)

theorem bindingStamps_strict (p : Persistence) : Strict (bindingStamps p) := by
  unfold Strict bindingStamps
  exact List.pairwise_map.mpr ((zipIdx_strict p.live.bindings 0).imp id)

theorem ofPersistence_names_perm (p : Persistence) :
    (nameEntries (ofPersistence p).names).Perm (bindingStamps p) := by
  let bs := p.live.bindings.zipIdx.map fun e => (e.1.parent, (e.1.name, (e.1.inode, e.2)))
  show (nameEntries ((group bs).map fun _ es => group es)).Perm _
  rw [nameEntries_map_group]
  have mid : (flatWith (fun q (es : List (String × (Nat × Nat))) =>
      (entries (group (cmp := compare) es)).map (tagP q)) (group (cmp := compare) bs)).Perm
      (bs.map fun kv => tagP kv.1 ((kv.2.1, kv.2.2.1), kv.2.2.2)) := by
    refine List.Perm.trans ?_ (perm_groupWith' (cmp := compare)
      (fun q (e : String × (Nat × Nat)) => tagP q ((e.1, e.2.1), e.2.2))
      (fun y => y.1.1.1) (fun _ _ => rfl) bs)
    unfold flatWith
    apply flatMap_perm_each
    intro kv _
    refine ((entries_group_perm kv.2).map (tagP kv.1)).trans ?_
    simp only [tagged, List.map_map]
    exact List.Perm.refl _
  have eq : (bs.map fun kv => tagP kv.1 ((kv.2.1, kv.2.2.1), kv.2.2.2)) = bindingStamps p := by
    simp only [bs, bindingStamps, List.map_map]
    rfl
  exact eq ▸ mid

theorem ofPersistence_wf (p : Persistence) : (ofPersistence p).WF := by
  have hi := zipIdx_tagged p.live.inodes (·.id) id
  have hf := zipIdx_tagged p.files (·.inode)
    (fun w => (⟨w.stable, Hist.ofList w.pending⟩ : FileSlot))
  have hd := zipIdx_tagged p.directories (·.directory)
    (fun w => (⟨versionRoot w.stable, Hist.ofList (w.pending.map versionRoot)⟩ : DirSlot))
  let bs := p.live.bindings.zipIdx.map fun e => (e.1.parent, (e.1.name, (e.1.inode, e.2)))
  let L := bindingStamps p
  have strictL : Strict L := bindingStamps_strict p
  have belowL : ∀ x ∈ L, x.2 < p.live.bindings.length := by
    intro x inside
    simp only [L, bindingStamps, List.mem_map] at inside
    obtain ⟨e, e_in, rfl⟩ := inside
    have := zipIdx_below p.live.bindings 0 e e_in
    simpa using this
  have permL : (nameEntries (ofPersistence p).names).Perm L := ofPersistence_names_perm p
  have clockI : p.live.inodes.length ≤ (ofPersistence p).clock := by
    simp only [ofPersistence]; omega
  have clockB : p.live.bindings.length ≤ (ofPersistence p).clock := by
    simp only [ofPersistence]; omega
  have clockF : p.files.length ≤ (ofPersistence p).clock := by
    simp only [ofPersistence]; omega
  have clockD : p.directories.length ≤ (ofPersistence p).clock := by
    simp only [ofPersistence]; omega
  refine ⟨?_, ?_, strictL.distinct.perm permL.symm, ?_, ?_, ?_, ?_, ?_⟩
  · exact MapWF.grouped hi.1 fun x inside => Nat.lt_of_lt_of_le (hi.2 x inside) clockI
  · intro k l found e e_in
    have := group_mem (cmp := compare) found
    subst this
    obtain ⟨kv, kv_in, rfl⟩ := List.mem_map.mp e_in
    obtain ⟨kv_in, key⟩ := List.mem_filter.mp kv_in
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp kv_in
    simpa using key
  · intro x inside
    exact Nat.lt_of_lt_of_le (belowL x (permL.mem_iff.mp inside)) clockB
  · intro q m found
    simp only [ofPersistence] at found
    rw [TreeMap.getElem?_map] at found
    cases hq : (group (cmp := compare) bs)[q]? with
    | none => simp [bs, hq] at found
    | some es =>
      simp only [bs, hq, Option.map_some, Option.some.injEq] at found
      subst found
      have es_eq := group_mem (cmp := compare) hq
      subst es_eq
      refine VersionWF.ofGroup (c := p.live.bindings.length) ?_ ?_
      · unfold Strict tagged
        rw [List.map_map]
        have base : bs.Pairwise (fun a b => a.2.2.2 < b.2.2.2) := by
          simp only [bs]
          exact List.pairwise_map.mpr ((zipIdx_strict p.live.bindings 0).imp id)
        exact List.pairwise_map.mpr (base.filter _)
      · intro x inside
        obtain ⟨kv, kv_in, rfl⟩ := List.mem_map.mp inside
        obtain ⟨kv_in, _⟩ := List.mem_filter.mp kv_in
        simp only [bs, List.mem_map] at kv_in
        obtain ⟨e, e_in, rfl⟩ := kv_in
        have := zipIdx_below p.live.bindings 0 e e_in
        simpa using this
  · exact MapWF.grouped hf.1 fun x inside => Nat.lt_of_lt_of_le (hf.2 x inside) clockF
  · exact MapWF.grouped hd.1 fun x inside => Nat.lt_of_lt_of_le (hd.2 x inside) clockD
  · intro d l found e e_in
    have := group_mem (cmp := compare) found
    subst this
    obtain ⟨kv, kv_in, rfl⟩ := List.mem_map.mp e_in
    obtain ⟨kv_in, _⟩ := List.mem_filter.mp kv_in
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp kv_in
    refine ⟨versionRoot_wf _, fun v v_in => ?_⟩
    have : v ∈ z.1.pending.map versionRoot := List.mem_reverse.mp v_in
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp this
    exact versionRoot_wf b

end Core

end Fvapi.Store.ModelTables

namespace Fvapi.Store.ModelTables

open Std

/-! Store walks SW-N24: exact sizes beside the keyed tables (each live inode key's byte length,
their total, the file + directory window entry counts), maintained per step from the touched key
alone (no OLD payload or window recount) and computed once at the producers (fresh, import, crash
install). `run`'s fuel and `emit`'s window guard read them. -/
structure Sizes where
  lengths : TreeMap Nat Nat compare
  bytes : Nat
  files : Nat
  directories : Nat

namespace Sizes

/-- The caches equal the tables' keyed totals. -/
structure Exact (s : Sizes) (t : Core) : Prop where
  lengths : ∀ k : Nat, s.lengths[k]? = t.inodes[k]?.map bucketBytes
  bytes : s.bytes = keyedTotal (fun _ l => bucketBytes l) t.inodes
  files : s.files = keyedTotal (fun _ (l : List (FileSlot × Nat)) => l.length) t.files
  directories :
    s.directories = keyedTotal (fun _ (l : List (DirSlot × Nat)) => l.length) t.directories

/-- Computed from the tables: the producers alone. -/
def ofCore (t : Core) : Sizes :=
  -- One pass over the payloads (the per-key lengths); the total sums those cached lengths.
  let lengths := t.inodes.map fun _ l => bucketBytes l
  ⟨lengths, keyedTotal (fun _ n => n) lengths, keyedTotal (fun _ l => l.length) t.files,
    keyedTotal (fun _ l => l.length) t.directories⟩

theorem ofCore_exact (t : Core) : (ofCore t).Exact t :=
  ⟨fun k => by simp [ofCore, TreeMap.getElem?_map],
    keyedTotal_map (fun _ n => n) (fun _ l => bucketBytes l) _ t.inodes fun _ _ => rfl, rfl, rfl⟩

/-- One successful step from the touched key alone (`Core.step` writes singletons). -/
def step (s : Sizes) (t : Core) : PersistenceOp → Sizes
  | .mutate node | .create node =>
    { lengths := s.lengths.insert node.id node.bytes.size
      bytes := s.bytes - (s.lengths[node.id]?).getD 0 + node.bytes.size
      files := s.files - bucketLength t.files node.id + 1
      directories := s.directories }
  | .syncFile inode => { s with files := s.files - bucketLength t.files inode + 1 }
  | .namespace parent _ _ =>
    { s with directories := s.directories - bucketLength t.directories parent + 1 }
  | .syncDirectory d => { s with directories := s.directories - bucketLength t.directories d + 1 }
  | .createDirectory d =>
    { s with directories := s.directories - bucketLength t.directories d + 1 }
  | .replaceCurrent _ _ =>
    { s with directories := s.directories - bucketLength t.directories t.root + 1 }
  | .sealRoot | .initialize _ | .adopt _ => s

private theorem put_count {β : Type} {c : Nat} {m : TreeMap Nat (List (β × Nat)) compare}
    (e : c = keyedTotal (fun _ (l : List (β × Nat)) => l.length) m) (k : Nat) (x : β × Nat) :
    c - bucketLength m k + 1 =
      keyedTotal (fun _ (l : List (β × Nat)) => l.length) (m.insert k [x]) := by
  rw [keyedTotal_put, e]
  rfl

private theorem put_node {s : Sizes} {t : Core} (e : s.Exact t) (node : Inode) (slot : FileSlot)
    (c : Nat) :
    ({ lengths := s.lengths.insert node.id node.bytes.size
       bytes := s.bytes - (s.lengths[node.id]?).getD 0 + node.bytes.size
       files := s.files - bucketLength t.files node.id + 1
       directories := s.directories } : Sizes).Exact
      { t with
        inodes := t.inodes.insert node.id [(node, c)]
        files := t.files.insert node.id [(slot, c)]
        clock := c + 1 } := by
  refine ⟨fun k => ?_, ?_, put_count e.files _ _, e.directories⟩
  · simp only
    rw [TreeMap.getElem?_insert, TreeMap.getElem?_insert]
    split
    · simp [bucketBytes]
    · exact e.lengths k
  · simp only
    rw [keyedTotal_put, ← e.bytes, ← e.lengths]
    simp [bucketBytes]

private theorem put_dir {s : Sizes} {t t' : Core} (e : s.Exact t) (d : Nat)
    (inodes : t'.inodes = t.inodes) (files : keyedTotal (fun _ (l : List (FileSlot × Nat)) =>
      l.length) t'.files = keyedTotal (fun _ (l : List (FileSlot × Nat)) => l.length) t.files)
    (dirs : ∃ x : DirSlot × Nat, t'.directories = t.directories.insert d [x]) :
    ({ s with directories := s.directories - bucketLength t.directories d + 1 } : Sizes).Exact
      t' := by
  obtain ⟨x, dirs⟩ := dirs
  exact ⟨fun k => by rw [inodes]; exact e.lengths k, by rw [inodes]; exact e.bytes,
    by rw [files]; exact e.files, by rw [dirs]; exact put_count e.directories _ _⟩

/-- The caches ignore the lock. -/
theorem Exact.withLock {s : Sizes} {t : Core} (e : s.Exact t) (lock : Nat) :
    s.Exact { t with lock } := ⟨e.lengths, e.bytes, e.files, e.directories⟩

/-- The caches ignore which directory is the root. -/
theorem Exact.withRoot {s : Sizes} {t : Core} (e : s.Exact t) (root : Nat) :
    s.Exact { t with root } := ⟨e.lengths, e.bytes, e.files, e.directories⟩

private theorem same {s : Sizes} {t t' : Core} (e : s.Exact t) (inodes : t'.inodes = t.inodes)
    (files : t'.files = t.files) (dirs : t'.directories = t.directories) : s.Exact t' :=
  ⟨fun k => by rw [inodes]; exact e.lengths k, by rw [inodes]; exact e.bytes,
    by rw [files]; exact e.files, by rw [dirs]; exact e.directories⟩

/-- The maintained caches stay exact through every successful step. -/
theorem step_exact {s : Sizes} {t c : Core} {op : PersistenceOp} (e : s.Exact t)
    (ran : t.step op = .ok c) : (s.step t op).Exact c := by
  unfold Core.step at ran
  cases op with
  | mutate node =>
    cases hw : t.fileWindow? node.id with
    | none => simp [hw, require, bind, Except.bind] at ran
    | some old =>
      simp only [hw, require, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact put_node e node _ _
  | create node =>
    cases hc : ((t.inode node.id).isSome || (t.fileWindow? node.id).isSome)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact put_node e node _ _
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | syncFile inode =>
    cases hn : t.inode inode with
    | none => simp [hn, require, bind, Except.bind] at ran
    | some node =>
      cases hc : !(t.fileWindow? inode).isSome
      · simp only [hn, hc, require, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at ran
        subst ran
        exact ⟨e.lengths, e.bytes, put_count e.files _ _, e.directories⟩
      · simp [hn, hc, require, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | «namespace» parent name inode =>
    cases hw : t.directoryWindow? parent with
    | none => simp [hw, require, bind, Except.bind] at ran
    | some window =>
      cases hc : (parent == t.root && name == "CURRENT" && t.selector.initialized)
      · simp only [hw, hc, require, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at ran
        subst ran
        refine put_dir e parent ?_ ?_ ?_ <;> first | rfl | exact ⟨_, rfl⟩
      · simp [hw, hc, require, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | syncDirectory directory =>
    cases hw : t.directoryWindow? directory with
    | none => simp [hw, require, bind, Except.bind] at ran
    | some window =>
      simp only [hw, require, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      refine put_dir e directory ?_ ?_ ?_
      · rfl
      · exact keyedTotal_map _ _ _ _ fun _ slots => List.length_map ..
      · exact ⟨_, rfl⟩
  | createDirectory directory =>
    cases hc : (t.directoryWindow? directory).isSome
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      refine put_dir e directory ?_ ?_ ?_ <;> first | rfl | exact ⟨_, rfl⟩
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | replaceCurrent selected temporary =>
    cases hc : (!t.selector.initialized || t.selector.replacement.isSome ||
        temporary == "CURRENT" || t.binding t.root temporary != some selected.inode)
    · cases hw : t.directoryWindow? t.root with
      | none => simp [hw, hc, require, bind, Except.bind] at ran
      | some window =>
        simp only [hw, hc, require, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at ran
        subst ran
        refine put_dir e t.root ?_ ?_ ?_ <;> first | rfl | exact ⟨_, rfl⟩
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | sealRoot =>
    cases hc : !t.sealed t.root
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact same e rfl rfl rfl
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | «initialize» selected =>
    cases hc : (t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root || !t.sealed t.parent)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact same e rfl rfl rfl
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | adopt selected =>
    cases hc : (!t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact same e rfl rfl rfl
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran

end Sizes

/-- The model persistence the interpreter runs on (SW-N22): keyed tables + the shape `project` needs
(a proof, erased at runtime) + the SW-N24 size caches with their exactness (erased). -/
structure Tables where
  core : Core
  wf : core.WF
  /-- SW-N24 caches (`run`'s fuel, `emit`'s window guard). -/
  sizes : Sizes
  exact : sizes.Exact core

instance : Repr Tables := ⟨fun t n => reprPrec t.core n⟩

namespace Tables

@[inline] def inode (t : Tables) (id : Nat) : Option Inode := t.core.inode id

@[inline] def binding (t : Tables) (parent : Nat) (name : String) : Option Nat :=
  t.core.binding parent name

/-- `Persistence.step` on the tables; the result keeps the shape (`Core.step_wf`). -/
def step (t : Tables) (op : PersistenceOp) : Except Error Tables :=
  match ran : t.core.step op with
  | .ok c => .ok ⟨c, Core.step_wf t.wf ran, t.sizes.step t.core op, Sizes.step_exact t.exact ran⟩
  | .error e => .error e

@[inline] def windowCount (t : Tables) : Nat := t.sizes.files + t.sizes.directories
@[inline] def liveBytes (t : Tables) : Nat := t.sizes.bytes
@[inline] def root (t : Tables) : Nat := t.core.root
@[inline] def parent (t : Tables) : Nat := t.core.parent
@[inline] def lock (t : Tables) : Nat := t.core.lock
@[inline] def selector (t : Tables) : SelectorWindow := t.core.selector

def withLock (t : Tables) (lock : Nat) : Tables :=
  ⟨{ t.core with lock }, ⟨t.wf.inodes, t.wf.ids, t.wf.names, t.wf.namesBelow, t.wf.roots,
    t.wf.files, t.wf.directories, t.wf.versions⟩, t.sizes, t.exact.withLock lock⟩

def withRoot (t : Tables) (root : Nat) : Tables :=
  ⟨{ t.core with root }, ⟨t.wf.inodes, t.wf.ids, t.wf.names, t.wf.namesBelow, t.wf.roots,
    t.wf.files, t.wf.directories, t.wf.versions⟩, t.sizes, t.exact.withRoot root⟩

/-- The frozen value (charged diagnostics: observe, capture, crash, export enumeration). -/
def project (t : Tables) : Persistence := t.core.project

/-- The producers' tables (fresh, import, crash install): the caches computed once here. -/
def ofPersistence (p : Persistence) : Tables :=
  ⟨Core.ofPersistence p, Core.ofPersistence_wf p, Sizes.ofCore (Core.ofPersistence p),
    Sizes.ofCore_exact _⟩

/-- `sourceFromImage` over the tables. -/
def source (root : Nat) (t : Tables) (path : String) : SourceRead :=
  sourceWith t.inode t.binding root path

end Tables

end Fvapi.Store.ModelTables
