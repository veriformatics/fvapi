import FvapiProof.Store.N22Machine

/-! Store walks SW-N22, uniqueness of runtime identities (reviewer-34 S2 + S7). `RuntimeInv` = at
most one entry per present key in every table and name root (`Singletons`) + every file payload
carries its window's id (`FileIds`). Pinned to the frozen value: under `WF`,
`Singletons t ↔ UniqueIds t.project` (the frozen `Nodup` facts: live inode ids, names per live
parent, window ids, names per version); `RuntimeInv` is kept by every `Core.step` + lock write. -/
namespace FvapiProof.Store.N22Unique

open Fvapi.Store Fvapi.Store.ModelTables Std

section Single

variable {κ β : Type} {cmp : κ → κ → Ordering}

/-- At most one entry per present key. -/
def Single (m : TreeMap κ (List (β × Nat)) cmp) : Prop :=
  ∀ (k : κ) (l : List (β × Nat)), m[k]? = some l → l.length ≤ 1

private theorem map_const_replicate {α γ : Type} (l : List α) (c : γ) :
    l.map (fun _ => c) = List.replicate l.length c := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih, List.replicate_succ]

/-- A multimap's keys with multiplicity are duplicate-free iff each key holds ≤ 1 entry. -/
theorem single_keys [TransCmp cmp] [LawfulEqCmp cmp] (m : TreeMap κ (List (β × Nat)) cmp) :
    ((entries m).map (·.1.1)).Nodup ↔ Single m := by
  have e : (entries m).map (·.1.1) =
      m.toList.flatMap fun kv => List.replicate kv.2.length kv.1 := by
    simp only [entries, List.map_flatMap, List.map_map]
    congr 1
    funext kv
    exact map_const_replicate kv.2 kv.1
  rw [e]
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · rintro ⟨each, -⟩ k l found
    have inside := TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    exact List.nodup_replicate.mp (each (k, l) inside)
  · intro single
    refine ⟨fun kv inside => List.nodup_replicate.mpr
      (single kv.1 kv.2 (TreeMap.mem_toList_iff_getElem?_eq_some.mp inside)), ?_⟩
    refine TreeMap.distinct_keys_toList.imp fun {a b} distinct x hx y hy same => ?_
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy] at same
    exact distinct (by rw [same]; exact ReflCmp.compare_self)

theorem single_empty : Single ({} : TreeMap κ (List (β × Nat)) cmp) := by
  intro k l found
  first
    | cases found
    | simp [TreeMap.getElem?_emptyc] at found
    | simp [TreeMap.getElem?_empty] at found

theorem single_insert [TransCmp cmp] [LawfulEqCmp cmp] {m : TreeMap κ (List (β × Nat)) cmp}
    (h : Single m) (k : κ) (x : β × Nat) : Single (m.insert k [x]) := by
  intro k' l found
  rw [TreeMap.getElem?_insert] at found
  split at found
  · cases found
    simp
  · exact h k' l found

theorem single_erase [TransCmp cmp] [LawfulEqCmp cmp] {m : TreeMap κ (List (β × Nat)) cmp}
    (h : Single m) (k : κ) : Single (m.erase k) := by
  intro k' l found
  rw [TreeMap.getElem?_erase] at found
  split at found
  · cases found
  · exact h k' l found

theorem single_map {γ : Type} [TransCmp cmp] [LawfulEqCmp cmp]
    {m : TreeMap κ (List (β × Nat)) cmp} (h : Single m) (f : κ → (β × Nat) → (γ × Nat)) :
    Single (m.map fun k l => l.map (f k)) := by
  intro k l found
  rw [TreeMap.getElem?_map] at found
  cases hk : m[k]? with
  | none => rw [hk] at found; cases found
  | some l' =>
    rw [hk] at found
    simp only [Option.map_some, Option.some.injEq] at found
    subst found
    rw [List.length_map]
    exact h k l' hk

end Single

/-- At most one entry per present key: every table, every live name root, every version root. -/
structure Singletons (t : Core) : Prop where
  inodes : Single t.inodes
  files : Single t.files
  directories : Single t.directories
  names : ∀ (p : Nat) (m : NameMap), t.names[p]? = some m → Single m
  versions : ∀ (d : Nat) (l : List (DirSlot × Nat)), t.directories[d]? = some l →
    ∀ e ∈ l, Single e.1.stable ∧ ∀ v ∈ e.1.pending, Single v

/-- Every file payload (stable + pending) carries its window's id. -/
def FileIds (t : Core) : Prop :=
  ∀ (k : Nat) (l : List (FileSlot × Nat)), t.files[k]? = some l →
    ∀ e ∈ l, (∀ n, e.1.stable = some n → n.id = k) ∧ ∀ n ∈ e.1.pending, n.id = k

/-- The runtime identity invariant the model machine carries (`G4Model.MachineOK`). -/
structure RuntimeInv (t : Core) : Prop where
  single : Singletons t
  fileIds : FileIds t

theorem nameMap_single {t : Core} (s : Singletons t) (p : Nat) : Single (t.nameMap p) := by
  unfold Core.nameMap
  cases hp : t.names[p]? with
  | none => exact single_empty
  | some m => exact s.names p m hp

theorem edit_single {m : NameMap} (h : Single m) (name : String) (inode : Option Nat)
    (stamp : Nat) : Single (m.edit name inode stamp) := by
  unfold NameMap.edit
  cases inode with
  | none => exact single_erase h name
  | some id => exact single_insert h name (id, stamp)

private theorem head_mem {α : Type} {o : Option (List (α × Nat))} {v : α}
    (found : head? o = some v) : ∃ l, o = some l ∧ ∃ s, (v, s) ∈ l := by
  unfold head? at found
  split at found
  · rename_i value stamp rest
    cases found
    exact ⟨_, rfl, stamp, List.mem_cons_self⟩
  · cases found

theorem fileWindow_mem {t : Core} {k : Nat} {w : FileSlot} (found : t.fileWindow? k = some w) :
    ∃ l, t.files[k]? = some l ∧ ∃ s, (w, s) ∈ l := head_mem found

/-- Every live-inode lookup result carries the looked-up id. -/
theorem inode_id {t : Core} (h : t.WF) {k : Nat} {node : Inode} (found : t.inode k = some node) :
    node.id = k := FvapiProof.Store.N22Exact.Core.inode_id h found

section Steps

variable {t : Core}

/-- The table write of `mutate`/`create` keeps the invariant. -/
private theorem put_node (r : RuntimeInv t) (node : Inode) (slot : FileSlot)
    (ids : (∀ n, slot.stable = some n → n.id = node.id) ∧ ∀ n ∈ slot.pending, n.id = node.id) :
    RuntimeInv ({ t with
      inodes := t.inodes.insert node.id [(node, t.clock)]
      files := t.files.insert node.id [(slot, t.clock)]
      clock := t.clock + 1 } : Core) := by
  refine ⟨⟨single_insert r.single.inodes _ _, single_insert r.single.files _ _,
    r.single.directories, r.single.names, r.single.versions⟩, ?_⟩
  intro k l found e inside
  simp only at found
  rw [TreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    cases found
    simp only [List.mem_singleton] at inside
    subst inside
    have keq : node.id = k := LawfulEqCmp.eq_of_compare same
    subst keq
    exact ids
  · exact r.fileIds k l found e inside

/-- The table write of `syncFile` keeps the invariant. -/
private theorem put_file (r : RuntimeInv t) (k : Nat) (slot : FileSlot)
    (ids : (∀ n, slot.stable = some n → n.id = k) ∧ ∀ n ∈ slot.pending, n.id = k) :
    RuntimeInv ({ t with
      files := t.files.insert k [(slot, t.clock)]
      clock := t.clock + 1 } : Core) := by
  refine ⟨⟨r.single.inodes, single_insert r.single.files _ _, r.single.directories,
    r.single.names, r.single.versions⟩, ?_⟩
  intro k' l found e inside
  simp only at found
  rw [TreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    cases found
    simp only [List.mem_singleton] at inside
    subst inside
    have keq : k = k' := LawfulEqCmp.eq_of_compare same
    subst keq
    exact ids
  · exact r.fileIds k' l found e inside

/-- A directory-window write whose slot's versions are single-entry keeps the singletons. -/
private theorem put_dir_single (s : Singletons t) (d : Nat) (slot : DirSlot)
    (vs : Single slot.stable ∧ ∀ v ∈ slot.pending, Single v) :
    ∀ (d' : Nat) (l : List (DirSlot × Nat)),
      (t.directories.insert d [(slot, t.clock)])[d']? = some l →
      ∀ e ∈ l, Single e.1.stable ∧ ∀ v ∈ e.1.pending, Single v := by
  intro d' l found e inside
  rw [TreeMap.getElem?_insert] at found
  split at found
  · cases found
    simp only [List.mem_singleton] at inside
    subst inside
    exact vs
  · exact s.versions d' l found e inside

/-- A directory window found under `d` has single-entry versions. -/
private theorem window_single (s : Singletons t) {d : Nat} {w : DirSlot}
    (found : t.directoryWindow? d = some w) : Single w.stable ∧ ∀ v ∈ w.pending, Single v := by
  obtain ⟨l, hl, stamp, inside⟩ := Core.directoryWindow_mem found
  exact s.versions d l hl (w, stamp) inside

/-- `namespace`/`replaceCurrent`'s write: a single-entry root under `p` + that root pushed as the
newest pending version of `p`'s window. -/
private theorem put_root (r : RuntimeInv t) (p : Nat) (root : NameMap) (window : DirSlot)
    (found : t.directoryWindow? p = some window) (single : Single root) :
    RuntimeInv ({ t with
      names := t.names.insert p root
      directories := t.directories.insert p
        [({ window with pending := window.pending.pushMany [root] }, t.clock)]
      clock := t.clock + 1 } : Core) := by
  have ws := window_single r.single found
  refine ⟨⟨r.single.inodes, r.single.files, single_insert r.single.directories _ _, ?_,
    put_dir_single r.single p _ ⟨ws.1, fun v hv => ?_⟩⟩, r.fileIds⟩
  · intro p' m hm
    simp only at hm
    rw [TreeMap.getElem?_insert] at hm
    split at hm
    · cases hm
      exact single
    · exact r.single.names p' m hm
  · rcases Hist.mem_pushMany_one.mp hv with rfl | old
    · exact single
    · exact ws.2 v old

/-- `stabilize` replaces a file slot by its live inode (id = the key) or keeps it. -/
private theorem stabilize_ids (h : t.WF) (directory k : Nat) (slot : FileSlot)
    (ids : (∀ n, slot.stable = some n → n.id = k) ∧ ∀ n ∈ slot.pending, n.id = k) :
    (∀ n, (t.stabilize directory k slot).stable = some n → n.id = k) ∧
      ∀ n ∈ (t.stabilize directory k slot).pending, n.id = k := by
  unfold Core.stabilize
  split
  · rename_i node hn
    split
    · refine ⟨fun n hs => ?_, fun n hp => absurd hp Hist.not_mem_empty⟩
      cases hs
      exact inode_id h hn
    · exact ids
  · exact ids

/-- `syncDirectory`'s write keeps the invariant. -/
private theorem sync_dir (h : t.WF) (r : RuntimeInv t) (directory : Nat) :
    RuntimeInv ({ t with
      files := t.stabilized directory
      directories := t.directories.insert directory
        [(⟨t.nameMap directory, Hist.empty⟩, t.clock)]
      clock := t.clock + 1 } : Core) := by
  refine ⟨⟨r.single.inodes, single_map r.single.files _, single_insert r.single.directories _ _,
    r.single.names, put_dir_single r.single directory _
      ⟨nameMap_single r.single directory, fun v hv => absurd hv Hist.not_mem_empty⟩⟩, ?_⟩
  intro k l found e inside
  simp only [Core.stabilized] at found
  rw [TreeMap.getElem?_map] at found
  cases hk : t.files[k]? with
  | none => rw [hk] at found; cases found
  | some l' =>
    rw [hk] at found
    simp only [Option.map_some, Option.some.injEq] at found
    subst found
    obtain ⟨e', inside', rfl⟩ := List.mem_map.mp inside
    exact stabilize_ids h directory k e'.1 (r.fileIds k l' hk e' inside')

/-- `createDirectory`'s write keeps the invariant. -/
private theorem new_dir (r : RuntimeInv t) (directory : Nat) :
    RuntimeInv ({ t with
      directories := t.directories.insert directory [(⟨{}, Hist.empty⟩, t.clock)]
      clock := t.clock + 1 } : Core) :=
  ⟨⟨r.single.inodes, r.single.files, single_insert r.single.directories _ _, r.single.names,
    put_dir_single r.single directory _ ⟨single_empty, fun _ hv => absurd hv Hist.not_mem_empty⟩⟩,
    r.fileIds⟩

/-- A selector-only write keeps the invariant. -/
private theorem select (r : RuntimeInv t) (s : SelectorWindow) :
    RuntimeInv ({ t with selector := s } : Core) := ⟨⟨r.single.inodes, r.single.files,
      r.single.directories, r.single.names, r.single.versions⟩, r.fileIds⟩

/-- Every successful step keeps the runtime identity invariant. -/
theorem step_runtime {t' : Core} {op : PersistenceOp} (h : t.WF) (r : RuntimeInv t)
    (ran : t.step op = .ok t') : RuntimeInv t' := by
  unfold Core.step at ran
  cases op with
  | mutate node =>
    cases hw : t.fileWindow? node.id with
    | none => simp [hw, require, bind, Except.bind] at ran
    | some old =>
      simp only [hw, require, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      obtain ⟨l, hl, stamp, inside⟩ := fileWindow_mem hw
      have old_ids := r.fileIds node.id l hl (old, stamp) inside
      refine put_node r node { old with pending := old.pending.pushMany [node] }
        ⟨old_ids.1, fun n hn => ?_⟩
      rcases Hist.mem_pushMany_one.mp hn with rfl | was
      · rfl
      · exact old_ids.2 n was
  | create node =>
    cases hc : ((t.inode node.id).isSome || (t.fileWindow? node.id).isSome)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      refine put_node r node ⟨none, Hist.empty.pushMany [node]⟩ ⟨(fun n hs => by cases hs),
        fun n hn => ?_⟩
      rcases Hist.mem_pushMany_one.mp hn with rfl | was
      · rfl
      · exact absurd was Hist.not_mem_empty
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | syncFile inode =>
    cases hn : t.inode inode with
    | none => simp [hn, require, bind, Except.bind] at ran
    | some node =>
      cases hc : !(t.fileWindow? inode).isSome
      · simp only [hn, hc, require, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at ran
        subst ran
        refine put_file r inode ⟨some node, Hist.empty⟩
          ⟨fun n hs => ?_, fun n hp => absurd hp Hist.not_mem_empty⟩
        cases hs
        exact inode_id h hn
      · simp [hn, hc, require, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | «namespace» parent name inode =>
    cases hw : t.directoryWindow? parent with
    | none => simp [hw, require, bind, Except.bind] at ran
    | some window =>
      cases hc : (parent == t.root && name == "CURRENT" && t.selector.initialized)
      · simp only [hw, hc, require, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at ran
        subst ran
        exact put_root r parent _ window hw (edit_single (nameMap_single r.single parent) _ _ _)
      · simp [hw, hc, require, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | syncDirectory directory =>
    cases hw : t.directoryWindow? directory with
    | none => simp [hw, require, bind, Except.bind] at ran
    | some window =>
      simp only [hw, require, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact sync_dir h r directory
  | createDirectory directory =>
    cases hc : (t.directoryWindow? directory).isSome
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact new_dir r directory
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
        have pr := put_root r t.root
          (((t.nameMap t.root).edit temporary none t.clock).edit "CURRENT"
            (some selected.inode) t.clock) window hw
          (edit_single (edit_single (nameMap_single r.single t.root) _ _ _) _ _ _)
        exact select pr _
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | sealRoot =>
    cases hc : !t.sealed t.root
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact select r _
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | «initialize» selected =>
    cases hc : (t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root || !t.sealed t.parent)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact select r _
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  | adopt selected =>
    cases hc : (!t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at ran
      subst ran
      exact select r _
    · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran

/-- The direct lock write (`ModelStore.withLock`) keeps the invariant. -/
theorem withLock_runtime (r : RuntimeInv t) (lock : Nat) :
    RuntimeInv ({ t with lock } : Core) := ⟨⟨r.single.inodes, r.single.files,
      r.single.directories, r.single.names, r.single.versions⟩, r.fileIds⟩

/-- The direct root write (`ModelStore.withRoot`) keeps the invariant. -/
theorem withRoot_runtime (r : RuntimeInv t) (root : Nat) :
    RuntimeInv ({ t with root } : Core) := ⟨⟨r.single.inodes, r.single.files,
      r.single.directories, r.single.names, r.single.versions⟩, r.fileIds⟩

/-- The shipped step (`Tables.step` = `Core.step` + its WF witness) keeps the invariant. -/
theorem tables_step_runtime {t t' : Tables} {op : PersistenceOp} (r : RuntimeInv t.core)
    (ran : Tables.step t op = .ok t') : RuntimeInv t'.core := by
  unfold Tables.step at ran
  split at ran
  · rename_i c hc
    cases ran
    exact step_runtime t.wf r hc
  · cases ran

/-- The shipped lock write keeps the invariant. -/
theorem tables_withLock_runtime {t : Tables} (r : RuntimeInv t.core) (lock : Nat) :
    RuntimeInv (Tables.withLock t lock).core := withLock_runtime r lock

/-- The shipped root write keeps the invariant. -/
theorem tables_withRoot_runtime {t : Tables} (r : RuntimeInv t.core) (root : Nat) :
    RuntimeInv (Tables.withRoot t root).core := withRoot_runtime r root

end Steps

section Frozen

/-- The frozen uniqueness of runtime identities (SW-N22 row): live inode ids, the names under each
live parent, file + directory window ids, the names within each version (not across versions). -/
structure UniqueIds (p : Persistence) : Prop where
  inodes : (p.live.inodes.map (·.id)).Nodup
  bindings : ∀ parent : Nat, ((p.live.bindings.filter (·.parent == parent)).map (·.name)).Nodup
  files : (p.files.map (·.inode)).Nodup
  directories : (p.directories.map (·.directory)).Nodup
  versions : ∀ w ∈ p.directories,
    (w.stable.map (·.name)).Nodup ∧ ∀ v ∈ w.pending, (v.map (·.name)).Nodup

/-- The frozen file-payload ids: each window's stable + pending inodes carry the window's id. -/
def FileIdsP (p : Persistence) : Prop :=
  ∀ w ∈ p.files, (∀ n, w.stable = some n → n.id = w.inode) ∧ ∀ n ∈ w.pending, n.id = w.inode

/-- `single_keys` through the stamp sort and any key-reading projection. -/
theorem sorted_keys {κ β : Type} {cmp : κ → κ → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]
    (m : TreeMap κ (List (β × Nat)) cmp) (f : ((κ × β) × Nat) → κ)
    (hf : ∀ x ∈ entries m, f x = x.1.1) :
    ((sortE (entries m)).map f).Nodup ↔ Single m := by
  rw [← single_keys m]
  have e : (sortE (entries m)).map f = (sortE (entries m)).map (·.1.1) :=
    List.map_congr_left fun x inside => hf x ((perm_sortE _).mem_iff.mp inside)
  rw [e]
  exact ((perm_sortE _).map _).nodup_iff

/-- A version's names are duplicate-free iff its root holds ≤ 1 entry per name. -/
theorem version_names (d : Nat) (m : NameMap) :
    ((Core.version d m).map (·.name)).Nodup ↔ Single m := by
  unfold Core.version
  rw [List.map_map]
  exact sorted_keys m _ fun _ _ => rfl

/-- The names under one live parent = that parent's root keys (up to order). -/
theorem bindings_names (t : Core) (q : Nat) :
    ((t.project.live.bindings.filter (·.parent == q)).map (·.name)).Perm
      ((entries (t.nameMap q)).map (·.1.1)) := by
  show ((((sortE (nameEntries t.names)).map Core.bindingValue).filter (·.parent == q)).map
    (·.name)).Perm _
  have p1 := (perm_sortE (nameEntries t.names)).trans (names_split t.names q)
  refine (((p1.map Core.bindingValue).filter (·.parent == q)).map (·.name)).trans ?_
  rw [List.map_append, List.filter_append, List.map_append]
  have gone : (((nameEntries t.names).filter (fun y => (y.1.1.1 == q) == false)).map
      Core.bindingValue).filter (·.parent == q) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have ne := (List.mem_filter.mp hy).2
    simp only [beq_eq_false_iff_ne, ne_eq, beq_iff_eq] at ne
    simp [Core.bindingValue, ne]
  have kept : (((entries (t.names[q]?.getD {})).map (tagP q)).map Core.bindingValue).filter
      (·.parent == q) = ((entries (t.names[q]?.getD {})).map (tagP q)).map Core.bindingValue := by
    rw [List.filter_eq_self]
    intro b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    simp [Core.bindingValue]
  rw [gone, kept, List.map_nil, List.nil_append, List.map_map, List.map_map]
  exact List.Perm.refl _

theorem mem_hist_map {α β : Type} {h : Hist α} {f : α → β} {v : β} :
    v ∈ h.map f ↔ ∃ r ∈ h, f r = v := by
  rw [FvapiProof.Store.N22Exact.Core.Hist.map_eq, List.mem_reverse, List.mem_map]
  exact Iff.rfl

/-- `Singletons` = the frozen `UniqueIds` of the projection (`WF` supplies inode id = key). -/
theorem singletons_iff {t : Core} (h : t.WF) : Singletons t ↔ UniqueIds t.project := by
  have hin : (t.project.live.inodes.map (·.id)).Nodup ↔ Single t.inodes := by
    show (((sortE (entries t.inodes)).map (·.1.2)).map (·.id)).Nodup ↔ _
    rw [List.map_map]
    refine sorted_keys t.inodes _ fun x inside => ?_
    obtain ⟨⟨k, v⟩, s⟩ := x
    obtain ⟨l, found, mem⟩ := mem_entries.mp inside
    exact h.ids k l found (v, s) mem
  have hfi : (t.project.files.map (·.inode)).Nodup ↔ Single t.files := by
    show (((sortE (entries t.files)).map Core.fileValue).map (·.inode)).Nodup ↔ _
    rw [List.map_map]
    exact sorted_keys t.files _ fun _ _ => rfl
  have hdi : (t.project.directories.map (·.directory)).Nodup ↔ Single t.directories := by
    show (((sortE (entries t.directories)).map Core.directoryValue).map (·.directory)).Nodup ↔ _
    rw [List.map_map]
    exact sorted_keys t.directories _ fun _ _ => rfl
  have hw : ∀ w, w ∈ t.project.directories ↔ ∃ d slot s l, t.directories[d]? = some l ∧
      (slot, s) ∈ l ∧ w = Core.directoryValue ((d, slot), s) := by
    intro w
    show w ∈ (sortE (entries t.directories)).map Core.directoryValue ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨⟨d, slot⟩, s⟩, inside, rfl⟩
      obtain ⟨l, found, mem⟩ := mem_entries.mp ((perm_sortE _).mem_iff.mp inside)
      exact ⟨d, slot, s, l, found, mem, rfl⟩
    · rintro ⟨d, slot, s, l, found, mem, rfl⟩
      exact ⟨((d, slot), s), (perm_sortE _).mem_iff.mpr (mem_entries.mpr ⟨l, found, mem⟩), rfl⟩
  constructor
  · intro s
    refine ⟨hin.mpr s.inodes, fun q => ?_, hfi.mpr s.files, hdi.mpr s.directories, ?_⟩
    · exact (bindings_names t q).nodup_iff.mpr ((single_keys _).mpr (nameMap_single s q))
    · intro w inside
      obtain ⟨d, slot, st, l, found, mem, rfl⟩ := (hw w).mp inside
      have vs := s.versions d l found (slot, st) mem
      refine ⟨(version_names d slot.stable).mpr vs.1, fun v hv => ?_⟩
      obtain ⟨r, hr, rfl⟩ := mem_hist_map.mp hv
      exact (version_names d r).mpr (vs.2 r hr)
  · intro u
    refine ⟨hin.mp u.inodes, hfi.mp u.files, hdi.mp u.directories, fun p m hm => ?_, ?_⟩
    · have := (single_keys _).mp ((bindings_names t p).nodup_iff.mp (u.bindings p))
      unfold Core.nameMap at this
      rwa [hm, Option.getD_some] at this
    · intro d l found e mem
      have vs := u.versions _ ((hw _).mpr ⟨d, e.1, e.2, l, found, mem, rfl⟩)
      refine ⟨(version_names d e.1.stable).mp vs.1, fun v hv => ?_⟩
      exact (version_names d v).mp (vs.2 _ (mem_hist_map.mpr ⟨v, hv, rfl⟩))

/-- `FileIds` = the frozen `FileIdsP` of the projection. -/
theorem fileIds_iff {t : Core} : FileIds t ↔ FileIdsP t.project := by
  have hw : ∀ w, w ∈ t.project.files ↔ ∃ k slot s l, t.files[k]? = some l ∧
      (slot, s) ∈ l ∧ w = Core.fileValue ((k, slot), s) := by
    intro w
    show w ∈ (sortE (entries t.files)).map Core.fileValue ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨⟨k, slot⟩, s⟩, inside, rfl⟩
      obtain ⟨l, found, mem⟩ := mem_entries.mp ((perm_sortE _).mem_iff.mp inside)
      exact ⟨k, slot, s, l, found, mem, rfl⟩
    · rintro ⟨k, slot, s, l, found, mem, rfl⟩
      exact ⟨((k, slot), s), (perm_sortE _).mem_iff.mpr (mem_entries.mpr ⟨l, found, mem⟩), rfl⟩
  constructor
  · intro f w inside
    obtain ⟨k, slot, s, l, found, mem, rfl⟩ := (hw w).mp inside
    have ids := f k l found (slot, s) mem
    refine ⟨ids.1, fun n hn => ids.2 n ?_⟩
    obtain ⟨r, hr, rfl⟩ := mem_hist_map.mp hn
    exact hr
  · intro f k l found e mem
    have ids := f _ ((hw _).mpr ⟨k, e.1, e.2, l, found, mem, rfl⟩)
    exact ⟨ids.1, fun n hn => ids.2 n (mem_hist_map.mpr ⟨n, hn, rfl⟩)⟩

end Frozen

section Entrances

open FvapiProof.Store.N22Exact.Core (VersionsOwned project_ofPersistence)

/-- A frozen value whose identities are unique, whose versions name their own directories and whose
file payloads carry their window ids converts to tables with the runtime invariant. -/
theorem ofPersistence_runtime {p : Persistence} (owned : VersionsOwned p) (u : UniqueIds p)
    (f : FileIdsP p) : RuntimeInv (Core.ofPersistence p) := by
  have back := project_ofPersistence p owned
  refine ⟨(singletons_iff (Core.ofPersistence_wf p)).mpr ?_, fileIds_iff.mpr ?_⟩
  · rw [back]
    exact u
  · rw [back]
    exact f

theorem fresh_unique : UniqueIds ModelIO.freshParent := by
  refine ⟨?_, fun q => ?_, ?_, ?_, ?_⟩ <;> simp [ModelIO.freshParent]

theorem fresh_fileIds : FileIdsP ModelIO.freshParent := by
  simp [FileIdsP, ModelIO.freshParent]

/-- The fresh machine's tables carry the runtime invariant. -/
theorem fresh_runtime : RuntimeInv (Core.ofPersistence ModelIO.freshParent) :=
  ofPersistence_runtime FvapiProof.Store.N22Machine.freshParent_owned fresh_unique fresh_fileIds

end Entrances

end FvapiProof.Store.N22Unique
