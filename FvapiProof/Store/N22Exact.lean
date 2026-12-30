import Fvapi.Store.ModelTables
import FvapiProof.Store.SurfacePrivate
import FvapiRef.Store.ModelTables
import FvapiRef.Store.ModelTablesList
import FvapiRef.Store.Persistence

/-! Store walks SW-N22: the keyed tables refine the frozen lists (`Persistence`): lookups = the
frozen first matches on `project`, each `step` = the frozen step on `project` (success state and
first error), `ofPersistence` = the frozen value back. -/
namespace FvapiProof.Store.N22Exact

open Fvapi.Store Fvapi.Store.ModelTables Std
open Fvapi.Store.ModelTables.Core (version bindingValue fileValue directoryValue)

open private Fvapi.Store.directoryWindow Fvapi.Store.sealedDirectory
  from FvapiRef.Store.Persistence

theorem find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: rest, same => by
    rw [List.find?_cons, List.find?_cons, same a (List.mem_cons_self ..),
      find?_congr fun x inside => same x (List.mem_cons_of_mem _ inside)]

theorem filter_congr' {α : Type} {p q : α → Bool} {l : List α} (same : ∀ x ∈ l, p x = q x) :
    l.filter p = l.filter q :=
  List.filter_congr same

namespace Core

variable {t : Core}

theorem mem_sortE {α : Type} {xs : List (α × Nat)} {x : α × Nat} : x ∈ sortE xs ↔ x ∈ xs :=
  (perm_sortE xs).mem_iff

/-- The frozen live inode lookup = the head of the id's list. -/
theorem inode_exact (h : t.WF) (id : Nat) : t.inode id = t.project.live.inode id := by
  simp only [Core.inode, Core.project, Image.inode]
  rw [List.find?_map]
  have same : ∀ x ∈ sortE (entries t.inodes),
      ((fun n : Inode => n.id == id) ∘ fun x : (Nat × Inode) × Nat => x.1.2) x = (x.1.1 == id) := by
    rintro ⟨⟨k, n⟩, s⟩ inside
    obtain ⟨l, found, mem⟩ := mem_entries.mp (mem_sortE.mp inside)
    have e : n.id = k := h.ids k l found (n, s) mem
    simp only [Function.comp, e]
  rw [find?_congr same, find?_key h.inodes.distinct h.inodes.ascending id]
  cases t.inodes[id]? with
  | none => rfl
  | some l => cases l <;> rfl

theorem mem_nameEntries {names : TreeMap Nat NameMap compare} {p : Nat} {n : String} {i s : Nat} :
    (((p, n), i), s) ∈ nameEntries names ↔ ∃ m, names[p]? = some m ∧ ((n, i), s) ∈ entries m := by
  simp only [nameEntries, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨p', m⟩, inMap, ⟨⟨n', i'⟩, s'⟩, inside, same⟩
    simp only [Prod.mk.injEq] at same
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := same
    exact ⟨m, TreeMap.mem_toList_iff_getElem?_eq_some.mp inMap, inside⟩
  · rintro ⟨m, found, inside⟩
    exact ⟨(p, m), TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, ((n, i), s), inside, rfl⟩

theorem nameMap_some {p : Nat} {m : NameMap} (found : t.names[p]? = some m) : t.nameMap p = m := by
  simp [Core.nameMap, found]

/-- The frozen first binding of `(parent, name)` = the head of that name's list in the parent's
root. -/
theorem find_name (h : t.WF) (parent : Nat) (name : String) :
    (sortE (nameEntries t.names)).find? (fun x => x.1.1 == (parent, name)) =
      match (t.nameMap parent)[name]? with
      | some (e :: _) => some (((parent, name), e.1), e.2)
      | _ => none := by
  have strict := strict_sortE h.names
  split
  · rename_i e rest found
    apply find?_least strict
    · refine mem_sortE.mpr (mem_nameEntries.mpr ?_)
      cases hp : t.names[parent]? with
      | none =>
        rw [Core.nameMap, hp, Option.getD_none, TreeMap.getElem?_emptyc] at found
        cases found
      | some m =>
        rw [nameMap_some hp] at found
        exact ⟨m, rfl, mem_entries.mpr ⟨_, found, List.mem_cons_self ..⟩⟩
    · simp
    · rintro ⟨⟨⟨p', n'⟩, i'⟩, s'⟩ inside key
      simp only [beq_iff_eq, Prod.mk.injEq] at key
      obtain ⟨rfl, rfl⟩ := key
      obtain ⟨m, hp, mem⟩ := mem_nameEntries.mp (mem_sortE.mp inside)
      obtain ⟨l, hl, mem'⟩ := mem_entries.mp mem
      rw [nameMap_some hp, hl] at found
      cases found
      rcases List.mem_cons.mp mem' with same | later
      · cases same
        exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp ((h.roots _ m hp).ascending _ _ hl)).1 _ later)
  · rename_i none_case
    rw [List.find?_eq_none]
    rintro ⟨⟨⟨p', n'⟩, i'⟩, s'⟩ inside key
    simp only [beq_iff_eq, Prod.mk.injEq] at key
    obtain ⟨rfl, rfl⟩ := key
    obtain ⟨m, hp, mem⟩ := mem_nameEntries.mp (mem_sortE.mp inside)
    obtain ⟨l, hl, mem'⟩ := mem_entries.mp mem
    rw [nameMap_some hp, hl] at none_case
    cases l with
    | nil => exact absurd mem' List.not_mem_nil
    | cons e rest => exact none_case e rest rfl

/-- The frozen live binding lookup = the head of that name's list. -/
theorem binding_exact (h : t.WF) (parent : Nat) (name : String) :
    t.binding parent name = t.project.live.binding parent name := by
  simp only [Core.binding, NameMap.lookup, Core.project, Image.binding]
  rw [List.find?_map]
  have same : ∀ x ∈ sortE (nameEntries t.names),
      ((fun b : Binding => b.parent == parent && b.name == name) ∘ bindingValue) x =
        (x.1.1 == (parent, name)) := by
    rintro ⟨⟨⟨p', n'⟩, i'⟩, s'⟩ _
    rw [Bool.eq_iff_iff]
    simp [Function.comp, bindingValue, Prod.mk.injEq]
  rw [find?_congr same, find_name h parent name]
  cases (t.nameMap parent)[name]? with
  | none => rfl
  | some l => cases l <;> rfl

theorem Hist.map_pushMany_one {α β : Type} (h : Hist α) (x : α) (f : α → β) :
    (h.pushMany [x]).map f = h.map f ++ [f x] := by
  have gen : ∀ (xs : List α) (acc : List β),
      xs.foldl (fun acc y => f y :: acc) acc = xs.foldl (fun acc y => f y :: acc) [] ++ acc := by
    intro xs
    induction xs with
    | nil => simp
    | cons y rest ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih, ih [f y]]
      simp
  show (h.pushMany [x]).newest.foldl (fun acc y => f y :: acc) [] =
    h.newest.foldl (fun acc y => f y :: acc) [] ++ [f x]
  simp only [Hist.pushMany, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.reverseAux,
    List.foldl_cons]
  exact gen h.newest [f x]

/-- The frozen first file window of an inode = the head of its list. -/
theorem fileWindow_exact (h : t.WF) (id : Nat) :
    t.project.files.find? (fun window => window.inode == id) =
      (t.fileWindow? id).map fun slot => ⟨id, slot.stable, slot.pending.map _root_.id⟩ := by
  simp only [Core.project]
  rw [List.find?_map]
  have same : ∀ x ∈ sortE (entries t.files),
      ((fun window : FileWindow => window.inode == id) ∘ fileValue) x = (x.1.1 == id) := by
    intro x _
    rfl
  rw [find?_congr same, find?_key h.files.distinct h.files.ascending id]
  simp only [Core.fileWindow?]
  cases t.files[id]? with
  | none => rfl
  | some l => cases l <;> rfl

/-- The frozen first directory window = the head of its list. -/
theorem directoryWindow_exact (h : t.WF) (d : Nat) :
    t.project.directories.find? (fun window => window.directory == d) =
      (t.directoryWindow? d).map fun slot =>
        ⟨d, version d slot.stable, slot.pending.map (version d)⟩ := by
  simp only [Core.project]
  rw [List.find?_map]
  have same : ∀ x ∈ sortE (entries t.directories),
      ((fun window : DirectoryWindow => window.directory == d) ∘ directoryValue) x =
        (x.1.1 == d) := by
    intro x _
    rfl
  rw [find?_congr same, find?_key h.directories.distinct h.directories.ascending d]
  simp only [Core.directoryWindow?]
  cases t.directories[d]? with
  | none => rfl
  | some l => cases l <;> rfl

/-- Filter-all + snoc on the live inode list = an insert at the clock. -/
theorem inodes_insert (h : t.WF) (node : Inode) :
    (sortE (entries (t.inodes.insert node.id [(node, t.clock)]))).map (·.1.2) =
      t.project.live.inodes.filter (fun old => old.id != node.id) ++ [node] := by
  rw [sortE_insert h.inodes.distinct h.inodes.below, List.map_append]
  simp only [Core.project, List.map_cons, List.map_nil]
  congr 1
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  rintro ⟨⟨k, n⟩, s⟩ inside
  obtain ⟨l, found, mem⟩ := mem_entries.mp (mem_sortE.mp inside)
  have e : n.id = k := h.ids k l found (n, s) mem
  simp [Function.comp, e, bne]

/-- Filter-all + snoc on the file windows = an insert at the clock. -/
theorem files_insert (h : t.WF) (id : Nat) (slot : FileSlot) :
    (sortE (entries (t.files.insert id [(slot, t.clock)]))).map fileValue =
      t.project.files.filter (fun window => window.inode != id) ++
        [⟨id, slot.stable, slot.pending.map _root_.id⟩] := by
  rw [sortE_insert h.files.distinct h.files.below, List.map_append]
  simp only [Core.project, List.map_cons, List.map_nil]
  congr 1
  rw [List.filter_map]
  rfl

/-- Filter-all + snoc on the directory windows = an insert at the clock. -/
theorem directories_insert (h : t.WF) (d : Nat) (slot : DirSlot) :
    (sortE (entries (t.directories.insert d [(slot, t.clock)]))).map directoryValue =
      t.project.directories.filter (fun window => window.directory != d) ++
        [⟨d, version d slot.stable, slot.pending.map (version d)⟩] := by
  rw [sortE_insert h.directories.distinct h.directories.below, List.map_append]
  simp only [Core.project, List.map_cons, List.map_nil]
  congr 1
  rw [List.filter_map]
  rfl

theorem mem_tagP {p : Nat} {xs : List ((String × Nat) × Nat)} {y : ((Nat × String) × Nat) × Nat} :
    y ∈ xs.map (tagP p) ↔ y.1.1.1 = p ∧ ((y.1.1.2, y.1.2), y.2) ∈ xs := by
  rcases y with ⟨⟨⟨q, n⟩, i⟩, s⟩
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨⟨n', i'⟩, s'⟩, inside, same⟩
    simp only [tagP, Prod.mk.injEq] at same
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := same
    exact ⟨rfl, inside⟩
  · rintro ⟨rfl, inside⟩
    exact ⟨_, inside, rfl⟩

/-- A parent's bindings in the global stamp order = its root's entries in stamp order. -/
theorem parent_slice {N : TreeMap Nat NameMap compare} (d : Distinct (nameEntries N)) (p : Nat)
    (root : VersionWF (N[p]?.getD {})) :
    (sortE (nameEntries N)).filter (fun x => x.1.1.1 == p) =
      (sortE (entries (N[p]?.getD {}))).map (tagP p) := by
  apply strict_unique ((strict_sortE d).filter _)
  · exact List.pairwise_map.mpr ((strict_sortE root.distinct).imp id)
  · rintro ⟨⟨⟨q, n⟩, i⟩, s⟩
    rw [List.mem_filter, mem_sortE, mem_tagP, mem_sortE, mem_nameEntries]
    simp only [beq_iff_eq]
    constructor
    · rintro ⟨⟨m, found, inside⟩, rfl⟩
      rw [found]
      exact ⟨rfl, inside⟩
    · rintro ⟨rfl, inside⟩
      cases found : N[q]? with
      | none =>
        rw [found, Option.getD_none, entries_empty] at inside
        exact absurd inside List.not_mem_nil
      | some m =>
        rw [found] at inside
        exact ⟨⟨m, rfl, inside⟩, rfl⟩

/-- A version snapshot = the parent's slice of the live bindings (the frozen pending version). -/
theorem version_slice {N : TreeMap Nat NameMap compare} (d : Distinct (nameEntries N)) (p : Nat)
    (root : VersionWF (N[p]?.getD {})) :
    version p (N[p]?.getD {}) =
      ((sortE (nameEntries N)).map bindingValue).filter fun b => b.parent == p := by
  rw [List.filter_map]
  have same : ((sortE (nameEntries N)).filter ((fun b : Binding => b.parent == p) ∘ bindingValue)) =
      (sortE (nameEntries N)).filter (fun x => x.1.1.1 == p) := List.filter_congr fun _ _ => rfl
  rw [same, parent_slice d p root, List.map_map]
  rfl

theorem pair_beq (a : Nat) (b : String) (c : Nat) (d : String) :
    ((a, b) == (c, d)) = (a == c && b == d) := by
  rw [Bool.eq_iff_iff]
  simp [Prod.mk.injEq]

/-- Without `(p, n)`: the other parents' entries + the root's other names. -/
theorem names_without (p : Nat) (n : String) :
    ((nameEntries t.names).filter fun x => !(x.1.1 == (p, n))).Perm
      ((nameEntries t.names).filter (fun y => (y.1.1.1 == p) == false) ++
        ((entries (t.names[p]?.getD {})).filter fun x => !(x.1.1 == n)).map (tagP p)) := by
  refine ((names_split t.names p).filter _).trans ?_
  rw [List.filter_append]
  apply List.Perm.append
  · rw [List.filter_filter]
    apply List.Perm.of_eq
    apply List.filter_congr
    rintro ⟨⟨⟨q, m⟩, i⟩, s⟩ _
    by_cases same : q = p
    · subst same; simp
    · simp [same, pair_beq]
  · rw [List.filter_map]
    apply List.Perm.of_eq
    congr 1
    apply List.filter_congr
    rintro ⟨⟨m, i⟩, s⟩ _
    simp [Function.comp, pair_beq]

/-- `replaceBinding` = the edited root inserted at the clock. -/
theorem bindings_edit (h : t.WF) (p : Nat) (n : String) (inode : Option Nat) :
    (sortE (nameEntries (t.names.insert p ((t.nameMap p).edit n inode t.clock)))).map
      bindingValue = (replaceBinding t.project.live p n inode).bindings := by
  let news := inode.toList.map fun id => (((p, n), id), t.clock)
  have sorted : sortE (nameEntries (t.names.insert p ((t.nameMap p).edit n inode t.clock))) =
      (sortE (nameEntries t.names)).filter (fun x => !(x.1.1 == (p, n))) ++ news := by
    apply sortE_eq
    · refine (names_insert_perm t.names p _).trans ?_
      refine (List.Perm.append_left _ ((entries_edit _ n inode t.clock).map (tagP p))).trans ?_
      rw [List.map_append]
      have newsEq : (inode.toList.map fun id => ((n, id), t.clock)).map (tagP p) = news := by
        cases inode <;> rfl
      rw [newsEq, ← List.append_assoc]
      apply List.Perm.append_right
      exact (names_without p n).symm.trans ((perm_sortE _).symm.filter _)
    · refine List.pairwise_append.mpr ⟨(strict_sortE h.names).filter _, ?_, ?_⟩
      · cases inode <;> simp [news]
      · intro a a_in b b_in
        have below := h.namesBelow a (mem_sortE.mp (List.mem_filter.mp a_in).1)
        cases inode with
        | none => simp [news] at b_in
        | some id =>
          simp only [news, Option.toList_some, List.map_cons, List.map_nil,
            List.mem_singleton] at b_in
          subst b_in
          exact below
  rw [sorted, List.map_append]
  simp only [replaceBinding, Core.project]
  congr 1
  · rw [List.filter_map]
    congr 1
  · cases inode <;> rfl

theorem any_find {α : Type} (p : α → Bool) : ∀ l : List α, l.any p = (l.find? p).isSome
  | [] => rfl
  | a :: rest => by
    rw [List.any_cons, List.find?_cons]
    cases pa : p a <;> simp [any_find p rest]

theorem files_any (h : t.WF) (id : Nat) :
    t.project.files.any (fun window => window.inode == id) = (t.fileWindow? id).isSome := by
  rw [any_find, fileWindow_exact h id]
  cases t.fileWindow? id <;> rfl

theorem directories_any (h : t.WF) (d : Nat) :
    t.project.directories.any (fun window => window.directory == d) =
      (t.directoryWindow? d).isSome := by
  rw [any_find, directoryWindow_exact h d]
  cases t.directoryWindow? d <;> rfl

/-- With no entry for `k`, filtering `k` out of the projection changes nothing. -/
theorem files_filter_absent (h : t.WF) {id : Nat} (absent : (t.fileWindow? id).isSome = false) :
    t.project.files.filter (fun window => window.inode != id) = t.project.files := by
  rw [List.filter_eq_self]
  intro w inside
  have := files_any h id
  rw [absent, List.any_eq_false] at this
  simpa [bne] using this w inside

theorem directories_filter_absent (h : t.WF) {d : Nat}
    (absent : (t.directoryWindow? d).isSome = false) :
    t.project.directories.filter (fun window => window.directory != d) = t.project.directories := by
  rw [List.filter_eq_self]
  intro w inside
  have := directories_any h d
  rw [absent, List.any_eq_false] at this
  simpa [bne] using this w inside

theorem Hist.map_eq {α β : Type} (h : Hist α) (f : α → β) : h.map f = (h.newest.map f).reverse := by
  have gen : ∀ (xs : List α) (acc : List β),
      xs.foldl (fun acc y => f y :: acc) acc = (xs.map f).reverse ++ acc := by
    intro xs
    induction xs with
    | nil => simp
    | cons y rest ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp
  show h.newest.foldl (fun acc y => f y :: acc) [] = _
  rw [gen]
  simp

theorem directoryWindow_frozen (h : t.WF) (d : Nat) :
    Fvapi.Store.directoryWindow t.project d =
      (t.directoryWindow? d).map fun slot =>
        ⟨d, version d slot.stable, slot.pending.map (version d)⟩ :=
  directoryWindow_exact h d

theorem sealed_frozen (h : t.WF) (d : Nat) :
    Fvapi.Store.sealedDirectory t.project d = t.sealed d := by
  unfold Fvapi.Store.sealedDirectory Core.sealed
  rw [directoryWindow_frozen h d]
  cases t.directoryWindow? d with
  | none => rfl
  | some slot =>
    simp only [Option.map_some, Option.any_some]
    rw [Hist.map_eq]
    show (slot.pending.newest.map (version d)).reverse.isEmpty = slot.pending.newest.isEmpty
    cases slot.pending.newest <;> simp

theorem foldl_or {α : Type} (f : α → Bool) :
    ∀ (l : List α) (b : Bool), l.foldl (fun found x => found || f x) b = (b || l.any f)
  | [], b => by simp
  | x :: rest, b => by
    rw [List.foldl_cons, foldl_or f rest, List.any_cons, Bool.or_assoc]

theorem boundUnder_eq (d id : Nat) :
    t.boundUnder d id = (entries (t.nameMap d)).any fun x => x.1.2 == id := by
  unfold Core.boundUnder
  rw [TreeMap.foldl_eq_foldl_toList]
  have step := foldl_or (fun kv : String × List (Nat × Nat) => kv.2.any fun e => e.1 == id)
    (t.nameMap d).toList false
  simp only [Bool.false_or] at step
  rw [step]
  unfold entries
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨kv, kv_in, e, e_in, he⟩
    exact ⟨((kv.1, e.1), e.2), ⟨kv, kv_in, e, e_in, rfl⟩, he⟩
  · rintro ⟨x, ⟨kv, kv_in, e, e_in, rfl⟩, he⟩
    exact ⟨kv, kv_in, e, e_in, he⟩

theorem boundUnder_exact (d id : Nat) :
    t.project.live.bindings.any (fun b => b.parent == d && b.inode == id) = t.boundUnder d id := by
  rw [boundUnder_eq, Bool.eq_iff_iff]
  simp only [Core.project, List.any_map, List.any_eq_true, mem_sortE, Function.comp,
    bindingValue, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨q, n⟩, i⟩, s⟩, inside, rfl, rfl⟩
    obtain ⟨m, found, mem⟩ := mem_nameEntries.mp inside
    exact ⟨((n, i), s), by rw [nameMap_some found]; exact mem, rfl⟩
  · rintro ⟨⟨⟨n, i⟩, s⟩, inside, rfl⟩
    cases found : t.names[d]? with
    | none =>
      rw [Core.nameMap, found, Option.getD_none, entries_empty] at inside
      exact absurd inside List.not_mem_nil
    | some m =>
      rw [nameMap_some found] at inside
      exact ⟨(((d, n), i), s), mem_nameEntries.mpr ⟨m, found, inside⟩, rfl, rfl⟩

theorem inode_id (h : t.WF) {k : Nat} {node : Inode} (found : t.inode k = some node) :
    node.id = k := by
  unfold Core.inode at found
  cases hl : t.inodes[k]? with
  | none => rw [hl] at found; cases found
  | some l =>
    rw [hl] at found
    cases l with
    | nil => cases found
    | cons e rest =>
      simp only [head?, Option.some.injEq] at found
      subst found
      exact h.ids k _ hl e (List.mem_cons_self ..)

/-- `stabilizedDirectories` on the projection = the keyed in-place map (stamps kept). -/
theorem stabilized_exact (h : t.WF) (d : Nat) :
    (sortE (entries (t.stabilized d))).map fileValue =
      Fvapi.Store.stabilizedDirectories t.project d := by
  unfold Core.stabilized
  rw [entries_map, sortE_map (fun kv : Nat × FileSlot => (kv.1, t.stabilize d kv.1 kv.2))
    h.files.distinct, List.map_map]
  unfold Fvapi.Store.stabilizedDirectories
  have files_eq : t.project.files = (sortE (entries t.files)).map fileValue := rfl
  rw [files_eq, List.map_map]
  apply List.map_congr_left
  rintro ⟨⟨k, slot⟩, s⟩ _
  simp only [Function.comp, fileValue, Core.stabilize, ← inode_exact h k, boundUnder_exact]
  cases hn : t.inode k with
  | none => rfl
  | some node =>
    have hid := inode_id h hn
    simp only
    split
    · rw [hid]
      rfl
    · rfl

/-- Erasing one name keeps the shape at the same clock (the first of replaceCurrent's two edits). -/
theorem WF.eraseName (h : t.WF) (p : Nat) (n : String) :
    ({ t with names := t.names.insert p ((t.nameMap p).edit n none t.clock) } : Core).WF := by
  have perm := entries_edit (t.nameMap p) n none t.clock
  simp only [Option.toList_none, List.map_nil] at perm
  have rep := names_replace (p := p) (m' := (t.nameMap p).edit n none t.clock) h.names
    h.namesBelow _ [] perm List.filter_sublist (fun x inside => absurd inside List.not_mem_nil)
    (by simp)
  refine ⟨h.inodes, h.ids, rep.1, ?_, ?_, h.files, h.directories, h.versions⟩
  · intro x inside
    rcases List.mem_append.mp ((names_insert_perm t.names p _).mem_iff.mp inside) with old | new
    · exact h.namesBelow x (List.mem_filter.mp old).1
    · obtain ⟨y, y_in, rfl⟩ := List.mem_map.mp new
      exact Core.root_below h p y (edit_none_sub _ n t.clock y y_in)
  · intro q m found
    rw [TreeMap.getElem?_insert] at found
    split at found
    · cases found
      exact (Core.root_wf h p).edit (Core.root_below h p) n none
    · exact h.roots q m found

theorem names_insert_twice (m : TreeMap Nat NameMap compare) (k : Nat) (a b : NameMap) :
    (nameEntries ((m.insert k a).insert k b)).Perm (nameEntries (m.insert k b)) := by
  refine (names_insert_perm _ k b).trans (List.Perm.trans ?_ (names_insert_perm m k b).symm)
  apply List.Perm.append_right
  refine ((names_insert_perm m k a).filter _).trans ?_
  rw [List.filter_append, List.filter_filter]
  have none : ((entries a).map (tagP k)).filter (fun y => (y.1.1.1 == k) == false) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y inside
    rw [tagP_keyed k a y inside]
    simp
  rw [none, List.append_nil]
  apply List.Perm.of_eq
  apply List.filter_congr
  intro y _
  cases (y.1.1.1 == k) <;> rfl

theorem version_empty (d : Nat) : version d ({} : NameMap) = [] := by
  simp [version, sortE, entries_empty]

theorem step_exact (h : t.WF) (op : PersistenceOp) :
    (t.step op).map Core.project = Fvapi.Store.step t.project op := by
  cases op with
  | mutate node =>
    have fw := fileWindow_exact h node.id
    cases hw : t.fileWindow? node.id with
    | none =>
      rw [hw] at fw
      simp [Core.step, Fvapi.Store.step, hw, fw, require, bind, Except.bind, Except.map]
    | some old =>
      rw [hw] at fw
      simp only [Core.step, Fvapi.Store.step, hw, fw, require, bind, Except.bind, pure,
        Except.pure, Except.map, Option.map_some]
      congr 1
      simp only [Core.project, replaceInode]
      congr 1
      · congr 1
        exact inodes_insert h node
      · rw [files_insert h node.id, Hist.map_pushMany_one]
        rfl
  | create node =>
    have iw := inode_exact h node.id
    have fa := files_any h node.id
    cases hc : ((t.inode node.id).isSome || (t.fileWindow? node.id).isSome) with
    | true =>
      have cond : (t.project.live.inode node.id).isSome = true ∨
          (t.project.files.any fun window => window.inode == node.id) = true := by
        rw [← iw, fa]
        simpa using hc
      simp only [Core.step, Fvapi.Store.step, hc, cond, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind, Except.map]
    | false =>
      have cond : ¬ ((t.project.live.inode node.id).isSome = true ∨
          (t.project.files.any fun window => window.inode == node.id) = true) := by
        rw [← iw, fa]
        simpa using hc
      have absent : (t.fileWindow? node.id).isSome = false := by
        simp only [Bool.or_eq_false_iff] at hc
        exact hc.2
      simp only [Core.step, Fvapi.Store.step, hc, cond, Bool.false_eq_true, ↓reduceIte, pure,
        Except.pure, Except.map]
      congr 1
      simp only [Core.project, replaceInode]
      congr 1
      · congr 1
        exact inodes_insert h node
      · rw [files_insert h node.id, files_filter_absent h absent, Hist.map_pushMany_one]
        rfl
  | syncFile inode =>
    have iw := inode_exact h inode
    have fa := files_any h inode
    cases hn : t.inode inode with
    | none =>
      rw [hn] at iw
      simp [Core.step, Fvapi.Store.step, hn, ← iw, require, bind, Except.bind, Except.map]
    | some node =>
      rw [hn] at iw
      cases hc : !(t.fileWindow? inode).isSome with
      | true =>
        have cond : ¬ (t.project.files.any fun window => window.inode == inode) = true := by
          rw [fa]
          simpa using hc
        simp [Core.step, Fvapi.Store.step, hn, ← iw, hc, cond, require, throw, throwThe,
          MonadExceptOf.throw, bind, Except.bind, Except.map]
      | false =>
        have cond : (t.project.files.any fun window => window.inode == inode) = true := by
          rw [fa]
          simpa using hc
        simp only [Core.step, Fvapi.Store.step, hn, ← iw, hc, cond, require, Bool.false_eq_true,
          not_true_eq_false, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.map]
        congr 1
        simp only [Core.project]
        congr 1
        rw [files_insert h inode]
        rfl
  | «namespace» parent name inode =>
    have dw := directoryWindow_frozen h parent
    cases hw : t.directoryWindow? parent with
    | none =>
      rw [hw] at dw
      simp [Core.step, Fvapi.Store.step, hw, dw, require, bind, Except.bind, Except.map]
    | some window =>
      rw [hw] at dw
      have ww := Core.window_wf h hw
      cases hc : (parent == t.root && name == "CURRENT" && t.selector.initialized) with
      | true =>
        have cond : (parent = t.project.root ∧ name = "CURRENT" ∧
            t.project.selector.initialized = true) = True := by
          apply eq_true
          show parent = t.root ∧ name = "CURRENT" ∧ t.selector.initialized = true
          simpa [and_assoc] using hc
        simp only [Core.step, Fvapi.Store.step, hw, dw, hc, cond, require, Option.map_some,
          ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.map]
      | false =>
        have cond : (parent = t.project.root ∧ name = "CURRENT" ∧
            t.project.selector.initialized = true) = False := by
          apply eq_false
          show ¬ (parent = t.root ∧ name = "CURRENT" ∧ t.selector.initialized = true)
          simpa [and_assoc] using hc
        let root := (t.nameMap parent).edit name inode t.clock
        have rootWF : VersionWF root :=
          (Core.root_wf h parent).edit (Core.root_below h parent) name inode
        have wf' := h.putRoot parent root window ww.1 ww.2 _ _ (entries_edit _ name inode t.clock)
          List.filter_sublist (by
            intro x inside
            cases inode with
            | none => simp at inside
            | some id =>
              simp only [Option.toList_some, List.map_cons, List.map_nil,
                List.mem_singleton] at inside
              subst inside
              rfl) (by cases inode <;> simp) rootWF
        have names' : Distinct (nameEntries (t.names.insert parent root)) := wf'.names
        have rootWF' : VersionWF ((t.names.insert parent root)[parent]?.getD {}) := by
          rw [TreeMap.getElem?_insert_self]
          exact rootWF
        have slice : version parent root =
            (replaceBinding t.project.live parent name inode).bindings.filter
              fun b => b.parent == parent := by
          have := version_slice names' parent rootWF'
          rw [TreeMap.getElem?_insert_self, Option.getD_some, bindings_edit h parent name inode]
            at this
          exact this
        simp only [Core.step, Fvapi.Store.step, hw, dw, hc, cond, require, Option.map_some,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.map]
        congr 1
        simp only [Core.project, replaceBinding]
        congr 1
        · congr 1
          exact bindings_edit h parent name inode
        · rw [directories_insert h parent, Hist.map_pushMany_one]
          simp only [replaceBinding] at slice
          rw [slice]
          rfl
  | syncDirectory directory =>
    have dw := directoryWindow_frozen h directory
    cases hw : t.directoryWindow? directory with
    | none =>
      rw [hw] at dw
      simp [Core.step, Fvapi.Store.step, hw, dw, require, bind, Except.bind, Except.map]
    | some window =>
      rw [hw] at dw
      have slice := version_slice h.names directory (Core.root_wf h directory)
      simp only [Core.step, Fvapi.Store.step, hw, dw, require, Option.map_some, bind,
        Except.bind, pure, Except.pure, Except.map]
      congr 1
      simp only [Core.project]
      congr 1
      · exact stabilized_exact h directory
      · rw [directories_insert h directory]
        dsimp only
        rw [show t.nameMap directory = t.names[directory]?.getD {} from rfl, slice]
        rfl
  | createDirectory directory =>
    have da := directories_any h directory
    cases hc : (t.directoryWindow? directory).isSome with
    | true =>
      have cond :
          (t.project.directories.any fun window => window.directory == directory) = true := by
        rw [da, hc]
      simp [Core.step, Fvapi.Store.step, hc, cond, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind, Except.map]
    | false =>
      have cond :
          ¬ (t.project.directories.any fun window => window.directory == directory) = true := by
        rw [da, hc]
        simp
      simp only [Core.step, Fvapi.Store.step, hc, cond, Bool.false_eq_true, ↓reduceIte, pure,
        Except.pure, Except.map]
      congr 1
      simp only [Core.project]
      congr 1
      rw [directories_insert h directory, directories_filter_absent h hc, version_empty]
      rfl
  | replaceCurrent selected temporary =>
    have be := binding_exact h t.root temporary
    cases hc : (!t.selector.initialized || t.selector.replacement.isSome ||
        temporary == "CURRENT" || t.binding t.root temporary != some selected.inode) with
    | true =>
      have cond : (t.project.selector.initialized ≠ true ∨
          t.project.selector.replacement.isSome = true ∨
          temporary = "CURRENT" ∨ t.project.live.binding t.project.root temporary ≠
            some selected.inode) = True := by
        apply eq_true
        show t.selector.initialized ≠ true ∨ t.selector.replacement.isSome = true ∨
          temporary = "CURRENT" ∨ t.project.live.binding t.root temporary ≠ some selected.inode
        rw [← be]
        simpa [or_assoc, and_assoc] using hc
      simp only [Core.step, Fvapi.Store.step, hc, cond, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind, Except.map]
    | false =>
      have cond : (t.project.selector.initialized ≠ true ∨
          t.project.selector.replacement.isSome = true ∨
          temporary = "CURRENT" ∨ t.project.live.binding t.project.root temporary ≠
            some selected.inode) = False := by
        apply eq_false
        show ¬ (t.selector.initialized ≠ true ∨ t.selector.replacement.isSome = true ∨
          temporary = "CURRENT" ∨ t.project.live.binding t.root temporary ≠ some selected.inode)
        rw [← be]
        simpa [or_assoc, and_assoc] using hc
      have dw := directoryWindow_frozen h t.root
      cases hw : t.directoryWindow? t.root with
      | none =>
        rw [hw] at dw
        simp only [Core.step, Fvapi.Store.step, hc, cond, hw, require, Bool.false_eq_true,
          ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.map]
        rw [show t.project.root = t.root from rfl, dw]
        rfl
      | some window =>
        rw [hw] at dw
        have ww := Core.window_wf h hw
        let R := t.nameMap t.root
        let R1 := R.edit temporary none t.clock
        let R2 := R1.edit "CURRENT" (some selected.inode) t.clock
        have p1 := entries_edit R temporary none t.clock
        simp only [Option.toList_none, List.map_nil, List.append_nil] at p1
        have p2 := entries_edit R1 "CURRENT" (some selected.inode) t.clock
        simp only [Option.toList_some, List.map_cons, List.map_nil] at p2
        have below1 : ∀ x ∈ entries R1, x.2 < t.clock := fun x inside =>
          Core.root_below h t.root x (edit_none_sub R temporary t.clock x inside)
        have wf1 : VersionWF R1 :=
          (Core.root_wf h t.root).edit (Core.root_below h t.root) temporary none
        have rootWF2 : VersionWF R2 := wf1.edit below1 "CURRENT" (some selected.inode)
        have wf2 := h.putRoot t.root R2 window ww.1 ww.2
          (((entries R).filter fun x => !(x.1.1 == temporary)).filter
            fun x => !(x.1.1 == "CURRENT"))
          [(("CURRENT", selected.inode), t.clock)]
          (p2.trans ((p1.filter _).append_right _))
          (List.filter_sublist.trans List.filter_sublist)
          (by intro x inside; rw [List.mem_singleton] at inside; subst inside; rfl)
          (by simp) rootWF2
        have names2 : Distinct (nameEntries (t.names.insert t.root R2)) := wf2.names
        -- the first edit as its own WF state t1
        have h1 := WF.eraseName h t.root temporary
        let t1 : Core := { t with names := t.names.insert t.root R1 }
        have t1map : t1.nameMap t.root = R1 := by
          show (t.names.insert t.root R1)[t.root]?.getD {} = R1
          rw [TreeMap.getElem?_insert_self]
          rfl
        have first : t1.project.live = replaceBinding t.project.live t.root temporary none := by
          show (⟨_, _⟩ : Image) = _
          simp only [replaceBinding, Core.project]
          congr 1
          exact bindings_edit h t.root temporary none
        have second := bindings_edit (t := t1) h1 t.root "CURRENT" (some selected.inode)
        rw [t1map, first] at second
        have same : sortE (nameEntries ((t.names.insert t.root R1).insert t.root R2)) =
            sortE (nameEntries (t.names.insert t.root R2)) :=
          sortE_eq ((names_insert_twice t.names t.root R1 R2).trans (perm_sortE _).symm)
            (strict_sortE names2)
        have bindings2 : (sortE (nameEntries (t.names.insert t.root R2))).map bindingValue =
            (replaceBinding (replaceBinding t.project.live t.root temporary none) t.root "CURRENT"
              (some selected.inode)).bindings := by
          rw [← same]
          exact second
        have rootAt : (t.names.insert t.root R2)[t.root]?.getD {} = R2 := by
          rw [TreeMap.getElem?_insert_self]
          rfl
        have rootWF2' : VersionWF ((t.names.insert t.root R2)[t.root]?.getD {}) := by
          rw [rootAt]
          exact rootWF2
        have slice := version_slice names2 t.root rootWF2'
        rw [rootAt, bindings2] at slice
        simp only [Core.step, Fvapi.Store.step, hc, cond, hw, require, Bool.false_eq_true,
          ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.map]
        rw [show t.project.root = t.root from rfl, dw]
        simp only [Option.map_some]
        congr 1
        simp only [Core.project]
        congr 1
        · show (⟨_, _⟩ : Image) = _
          simp only [replaceBinding]
          congr 1
        · rw [directories_insert h t.root, Hist.map_pushMany_one]
          simp only [replaceBinding] at slice
          rw [slice]
          rfl
  | sealRoot =>
    have sf := sealed_frozen h t.root
    cases hc : !t.sealed t.root with
    | true =>
      have cond : ¬ Fvapi.Store.sealedDirectory t.project t.project.root = true := by
        show ¬ Fvapi.Store.sealedDirectory t.project t.root = true
        rw [sf]
        simpa using hc
      simp [Core.step, Fvapi.Store.step, hc, cond, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind, Except.map]
    | false =>
      have cond : Fvapi.Store.sealedDirectory t.project t.project.root = true := by
        show Fvapi.Store.sealedDirectory t.project t.root = true
        rw [sf]
        simpa using hc
      simp only [Core.step, Fvapi.Store.step, hc, cond, Bool.false_eq_true, not_true_eq_false,
        ↓reduceIte, pure, Except.pure, Except.map]
      rfl
  | «initialize» selected =>
    have be := binding_exact h t.root "CURRENT"
    have sr := sealed_frozen h t.root
    have sp := sealed_frozen h t.parent
    cases hc : (t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root || !t.sealed t.parent) with
    | true =>
      have cond : t.project.selector.initialized ≠ false ∨
          t.project.live.binding t.project.root "CURRENT" ≠ some selected.inode ∨
          ¬ Fvapi.Store.sealedDirectory t.project t.project.root = true ∨
          ¬ Fvapi.Store.sealedDirectory t.project t.project.parent = true := by
        show t.selector.initialized ≠ false ∨ t.project.live.binding t.root "CURRENT" ≠
          some selected.inode ∨ ¬ Fvapi.Store.sealedDirectory t.project t.root = true ∨
          ¬ Fvapi.Store.sealedDirectory t.project t.parent = true
        rw [← be, sr, sp]
        simpa [or_assoc, and_assoc] using hc
      simp only [Core.step, Fvapi.Store.step, hc, cond, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind, Except.map]
    | false =>
      have cond : ¬ (t.project.selector.initialized ≠ false ∨
          t.project.live.binding t.project.root "CURRENT" ≠ some selected.inode ∨
          ¬ Fvapi.Store.sealedDirectory t.project t.project.root = true ∨
          ¬ Fvapi.Store.sealedDirectory t.project t.project.parent = true) := by
        show ¬ (t.selector.initialized ≠ false ∨ t.project.live.binding t.root "CURRENT" ≠
          some selected.inode ∨ ¬ Fvapi.Store.sealedDirectory t.project t.root = true ∨
          ¬ Fvapi.Store.sealedDirectory t.project t.parent = true)
        rw [← be, sr, sp]
        simpa [or_assoc, and_assoc] using hc
      simp only [Core.step, Fvapi.Store.step, hc, cond, Bool.false_eq_true, ↓reduceIte, pure,
        Except.pure, Except.map]
      rfl
  | adopt selected =>
    have be := binding_exact h t.root "CURRENT"
    have sr := sealed_frozen h t.root
    cases hc : (!t.selector.initialized || t.binding t.root "CURRENT" != some selected.inode ||
        !t.sealed t.root) with
    | true =>
      have cond : t.project.selector.initialized ≠ true ∨
          t.project.live.binding t.project.root "CURRENT" ≠ some selected.inode ∨
          ¬ Fvapi.Store.sealedDirectory t.project t.project.root = true := by
        show t.selector.initialized ≠ true ∨ t.project.live.binding t.root "CURRENT" ≠
          some selected.inode ∨ ¬ Fvapi.Store.sealedDirectory t.project t.root = true
        rw [← be, sr]
        simpa [or_assoc, and_assoc] using hc
      simp only [Core.step, Fvapi.Store.step, hc, cond, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind, Except.map]
    | false =>
      have cond : ¬ (t.project.selector.initialized ≠ true ∨
          t.project.live.binding t.project.root "CURRENT" ≠ some selected.inode ∨
          ¬ Fvapi.Store.sealedDirectory t.project t.project.root = true) := by
        show ¬ (t.selector.initialized ≠ true ∨ t.project.live.binding t.root "CURRENT" ≠
          some selected.inode ∨ ¬ Fvapi.Store.sealedDirectory t.project t.root = true)
        rw [← be, sr]
        simpa [or_assoc, and_assoc] using hc
      simp only [Core.step, Fvapi.Store.step, hc, cond, Bool.false_eq_true, ↓reduceIte, pure,
        Except.pure, Except.map]
      rfl

/-- Every version binding of a directory window names that window's directory (fresh, import and
crash install build versions by `filter (parent == window.directory)`). -/
def VersionsOwned (p : Persistence) : Prop :=
  ∀ w ∈ p.directories, (∀ b ∈ w.stable, b.parent = w.directory) ∧
    ∀ v ∈ w.pending, ∀ b ∈ v, b.parent = w.directory

theorem Hist.map_ofList {α β : Type} (xs : List α) (f : α → β) :
    (Hist.ofList xs).map f = xs.map f := by
  rw [Hist.map_eq]
  show (xs.reverse.map f).reverse = xs.map f
  rw [List.map_reverse, List.reverse_reverse]

theorem zipIdx_tagged_map {α κ β : Type} (xs : List α) (key : α → κ) (val : α → β) :
    tagged (xs.zipIdx.map fun e => (key e.1, (val e.1, e.2))) =
      xs.zipIdx.map fun e => ((key e.1, val e.1), e.2) := by
  simp [tagged, List.map_map, Function.comp]

theorem map_fst_zipIdx {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat), ((xs.zipIdx k).map fun e => f e.1) = xs.map f
  | [], _ => rfl
  | x :: rest, k => by
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, map_fst_zipIdx f rest (k + 1)]

theorem fst_mem_zipIdx {α : Type} : ∀ {xs : List α} {k : Nat} {e : α × Nat},
    e ∈ xs.zipIdx k → e.1 ∈ xs
  | [], _, _, inside => absurd inside List.not_mem_nil
  | x :: rest, k, e, inside => by
    rw [List.zipIdx_cons] at inside
    rcases List.mem_cons.mp inside with same | later
    · subst same
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (fst_mem_zipIdx later)

theorem version_versionRoot (d : Nat) (bs : List Binding) (owned : ∀ b ∈ bs, b.parent = d) :
    version d (Core.versionRoot bs) = bs := by
  unfold version Core.versionRoot
  rw [sortE_group (Core.zipIdx_tagged bs (·.name) (·.inode)).1, zipIdx_tagged_map, List.map_map]
  conv => rhs; rw [← List.map_id bs, ← map_fst_zipIdx id bs 0]
  apply List.map_congr_left
  intro e inside
  have := owned e.1 (fst_mem_zipIdx inside)
  simp [Function.comp, ← this]

theorem ofPersistence_inodes (p : Persistence) :
    (sortE (entries (Core.ofPersistence p).inodes)).map (·.1.2) = p.live.inodes := by
  have hi := Core.zipIdx_tagged p.live.inodes (·.id) (fun n => n)
  show (sortE (entries (group (cmp := compare)
    (p.live.inodes.zipIdx.map fun e => (e.1.id, (e.1, e.2)))))).map (·.1.2) = _
  rw [sortE_group hi.1]
  simp only [tagged, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans
    ((map_fst_zipIdx (fun n => n) p.live.inodes 0).trans (List.map_id' _))

theorem ofPersistence_bindings (p : Persistence) :
    (sortE (nameEntries (Core.ofPersistence p).names)).map bindingValue = p.live.bindings := by
  rw [sortE_eq (Core.ofPersistence_names_perm p) (Core.bindingStamps_strict p)]
  unfold Core.bindingStamps
  rw [List.map_map]
  exact (map_fst_zipIdx (fun b => b) p.live.bindings 0).trans (List.map_id' _)

theorem ofPersistence_files (p : Persistence) :
    (sortE (entries (Core.ofPersistence p).files)).map fileValue = p.files := by
  have hf := Core.zipIdx_tagged p.files (·.inode)
    (fun w => (⟨w.stable, Hist.ofList w.pending⟩ : FileSlot))
  show (sortE (entries (group (cmp := compare) (p.files.zipIdx.map fun e =>
    (e.1.inode, ((⟨e.1.stable, Hist.ofList e.1.pending⟩ : FileSlot), e.2)))))).map fileValue = _
  rw [sortE_group hf.1]
  simp only [tagged, List.map_map]
  refine (List.map_congr_left fun e _ => ?_).trans
    ((map_fst_zipIdx (fun w => w) p.files 0).trans (List.map_id' _))
  simp [Function.comp, fileValue, Hist.map_ofList]

theorem ofPersistence_directories (p : Persistence) (owned : VersionsOwned p) :
    (sortE (entries (Core.ofPersistence p).directories)).map directoryValue = p.directories := by
  have hd := Core.zipIdx_tagged p.directories (·.directory)
    (fun w => (⟨Core.versionRoot w.stable, Hist.ofList (w.pending.map Core.versionRoot)⟩ : DirSlot))
  show (sortE (entries (group (cmp := compare) (p.directories.zipIdx.map fun e =>
    (e.1.directory, ((⟨Core.versionRoot e.1.stable,
      Hist.ofList (e.1.pending.map Core.versionRoot)⟩ : DirSlot), e.2)))))).map directoryValue = _
  rw [sortE_group hd.1]
  simp only [tagged, List.map_map]
  refine (List.map_congr_left fun e inside => ?_).trans
    ((map_fst_zipIdx (fun w => w) p.directories 0).trans (List.map_id' _))
  have own := owned e.1 (fst_mem_zipIdx inside)
  simp only [Function.comp, directoryValue, Hist.map_ofList, List.map_map]
  rw [version_versionRoot _ _ own.1]
  have pend : (e.1.pending.map ((version e.1.directory) ∘ Core.versionRoot)) = e.1.pending := by
    conv => rhs; rw [← List.map_id e.1.pending]
    apply List.map_congr_left
    intro v v_in
    exact version_versionRoot _ _ (own.2 v v_in)
  rw [pend]

/-- The producer is exact: `ofPersistence` projects back to its input (version bindings owned). -/
theorem project_ofPersistence (p : Persistence) (owned : VersionsOwned p) :
    (Core.ofPersistence p).project = p := by
  cases p with
  | mk live files directories selector root parent lock =>
    cases live with
    | mk inodes bindings =>
      show (⟨⟨_, _⟩, _, _, _, _, _, _⟩ : Persistence) = _
      congr 2
      · exact ofPersistence_inodes _
      · exact ofPersistence_bindings _
      · exact ofPersistence_files _
      · exact ofPersistence_directories _ owned

theorem windowCount_exact :
    t.windowCount = t.project.files.length + t.project.directories.length := by
  unfold Core.windowCount
  have part : ∀ {β : Type} (m : TreeMap Nat (List (β × Nat)) compare),
      keyedTotal (fun _ (l : List (β × Nat)) => l.length) m = (sortE (entries m)).length := by
    intro β m
    rw [keyedTotal_toList, (perm_sortE _).length_eq]
    unfold entries
    rw [List.length_flatMap]
    simp
  simp only [Core.project, List.length_map]
  rw [part t.files, part t.directories]

theorem liveBytes_exact :
    t.liveBytes = (t.project.live.inodes.map fun inode => inode.bytes.size).sum := by
  unfold Core.liveBytes
  rw [keyedTotal_toList]
  simp only [Core.project, List.map_map]
  rw [mapSum_perm _ (perm_sortE _)]
  unfold entries
  generalize t.inodes.toList = kvs
  induction kvs with
  | nil => rfl
  | cons kv rest ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map]
    congr 1

end Core

end FvapiProof.Store.N22Exact
