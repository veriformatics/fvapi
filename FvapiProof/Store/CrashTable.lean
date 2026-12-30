import Fvapi.Store.Held
import FvapiProof.Store.CrashCalls
import FvapiProof.Store.SurfacePrivate
import FvapiRef.Store.NativeCalls

open private Fvapi.Store.Held.entry Fvapi.Store.Held.fromRoot Fvapi.Store.Held.opened
  Fvapi.Store.Held.moved Fvapi.Store.Held.identified from Fvapi.Store.Held

/-! U4B, B5: the process's descriptors as one table that the machine + the kernel both hold
(contract `docs/contracts/U4B-native.md` § 4, O8 + N4). `Table m k t`: the machine's live
descriptions, what it knows of each, + the kernel's open descriptors are the entries of `t`, no
others. Each answer changes them together. -/
namespace FvapiProof.Store.CrashTable

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Descriptor)

/-- One open descriptor. -/
structure Open where
  id : Nat
  file : Nat
  slot : String
  role : String
  /-- From the root (`""`); `$parent` = the directory that holds it. -/
  path : String
  inode : Nat
  position : Nat := 0
  facts : Option Files.Facts := none
  /-- It holds the store's lock. -/
  latched : Bool := false

/-- What the machine's description of it says. -/
def Open.view (o : Open) : Nat × Nat × String × String × Nat × Bool :=
  (o.id, o.file, o.slot, o.role, o.position, false)

/-- A path from the root on. -/
def own (path : String) : String := if path = "$root" then "" else path

def view (d : Description) : Nat × Nat × String × String × Nat × Bool :=
  (d.id, d.fd, d.slot, d.role, d.position, d.closed)

/-- What tells the lock's descriptor from the others. -/
def Open.mark (o : Open) : Nat × String × String × Bool := (o.id, o.slot, o.role, o.latched)

/-- One descriptor at most is the lock's, + its slot, its role each say which one. -/
def Lone (t : List Open) : Prop := ∀ a ∈ t.map Open.mark,
  (a.2.1 = "lock" ↔ a.2.2.1 = "lock") ∧ (a.2.2.2 = true → a.2.1 = "lock") ∧
    (a.2.1 = "lock" → ∀ b ∈ t.map Open.mark, b.2.1 = "lock" → b = a)

/-- A slot + a role for one descriptor more: the lock's both or neither, the lock's no second time.
-/
structure Apart (t : List Open) (slot role : String) : Prop where
  pair : slot = "lock" ↔ role = "lock"
  first : slot = "lock" → ∀ o ∈ t, o.slot ≠ "lock"

theorem Apart.plain {t : List Open} {slot role : String} (one : slot ≠ "lock")
    (other : role ≠ "lock") : Apart t slot role :=
  ⟨⟨fun h => absurd h one, fun h => absurd h other⟩, fun h => absurd h one⟩

theorem Lone.same {t t' : List Open} (lone : Lone t) (same : t'.map Open.mark = t.map Open.mark) :
    Lone t' := by
  unfold Lone
  rw [same]
  exact lone

theorem Lone.opens {t : List Open} {o : Open} (lone : Lone t) (apart : Apart t o.slot o.role)
    (new : o.latched = false) : Lone (t ++ [o]) := by
  have old : ∀ a ∈ t.map Open.mark, a.2.1 = "lock" → o.slot ≠ "lock" := by
    intro a inside is here
    obtain ⟨other, there, rfl⟩ := List.mem_map.mp inside
    exact apart.first here other there is
  intro a inside
  rw [List.map_append] at inside ⊢
  rcases List.mem_append.mp inside with inside | inside
  · obtain ⟨pair, named, single⟩ := lone a inside
    refine ⟨pair, named, fun is b there is' => ?_⟩
    rcases List.mem_append.mp there with there | there
    · exact single is b there is'
    · rw [List.mem_singleton.mp there] at is'
      exact absurd is' (old a inside is)
  · rw [List.mem_singleton.mp inside]
    refine ⟨apart.pair, fun h => absurd (new.symm.trans h) (by decide), fun is b there is' => ?_⟩
    rcases List.mem_append.mp there with there | there
    · exact absurd is (old b there is')
    · exact List.mem_singleton.mp there

theorem Lone.fewer {t t' : List Open} (lone : Lone t) (sub : ∀ o ∈ t', o ∈ t) : Lone t' := by
  have marks : ∀ a ∈ t'.map Open.mark, a ∈ t.map Open.mark := by
    intro a inside
    obtain ⟨o, there, rfl⟩ := List.mem_map.mp inside
    exact List.mem_map_of_mem (sub o there)
  intro a inside
  obtain ⟨pair, named, single⟩ := lone a (marks a inside)
  exact ⟨pair, named, fun is b there => single is b (marks b there)⟩

/-- The lock's descriptor by its slot. -/
theorem Lone.only {t : List Open} (lone : Lone t) {o other : Open} (inside : o ∈ t)
    (there : other ∈ t) (one : o.slot = "lock") (two : other.slot = "lock") : other.id = o.id :=
  congrArg Prod.fst ((lone o.mark (List.mem_map_of_mem inside)).2.2 one other.mark
    (List.mem_map_of_mem there) two)

/-- The lock's slot is there once at most. -/
theorem Lone.few : ∀ {t : List Open}, Lone t → (t.map Open.id).Nodup →
    (t.map Open.slot).count "lock" ≤ 1
  | [], _, _ => by simp
  | o :: t, lone, once => by
    rw [List.map_cons, List.nodup_cons] at once
    have rest := (lone.fewer fun _ => List.mem_cons_of_mem o).few once.2
    rw [List.map_cons, List.count_cons]
    by_cases named : o.slot = "lock"
    · have none' : (t.map Open.slot).count "lock" = 0 := by
        refine List.count_eq_zero.mpr fun inside => ?_
        obtain ⟨other, there, same⟩ := List.mem_map.mp inside
        have := lone.only List.mem_cons_self (List.mem_cons_of_mem o there) named same
        exact once.1 (this ▸ List.mem_map_of_mem there)
      rw [none']
      split <;> omega
    · simpa [named] using rest

theorem Lone.slot {t : List Open} (lone : Lone t) {o : Open} (inside : o ∈ t)
    (latched : o.latched = true) : o.slot = "lock" :=
  (lone o.mark (List.mem_map_of_mem inside)).2.1 latched

theorem Lone.role {t : List Open} (lone : Lone t) {o : Open} (inside : o ∈ t) :
    o.slot = "lock" ↔ o.role = "lock" := (lone o.mark (List.mem_map_of_mem inside)).1

structure Table (m : MachineOf Held) (k : Kernel) (t : List Open) : Prop where
  same : m.descriptions.map view = t.map Open.view
  entry : ∀ o ∈ t, m.persistence.entries.find? (·.id == o.id) = some ⟨o.id, o.path, o.facts⟩
  fresh : ∀ o ∈ t, o.id < m.nextDescription
  once : (t.map Open.id).Nodup
  held : ∀ o ∈ t, k.descriptor o.file = some ⟨o.file, o.inode, o.position⟩
  only : ∀ held ∈ k.held, held.file ∈ t.map Open.file
  files : (t.map Open.file).Nodup
  lock : m.locked = none ∧ k.locked = none ∧ (∀ o ∈ t, o.latched = false) ∨
    ∃ o ∈ t, o.latched = true ∧ m.locked = some o.id ∧ k.locked = some o.file
  lone : Lone t
  sole : (k.held.map Descriptor.file).Nodup
  buffers : ∀ buffer ∈ m.readBuffers, buffer.1 ∈ t.map Open.id

section Lists

variable {α β γ : Type}

theorem find_same {f : α → γ} {g : β → γ} {p : α → Bool} {q : β → Bool} :
    ∀ {xs : List α} {ys : List β}, xs.map f = ys.map g →
      (∀ x ∈ xs, ∀ y ∈ ys, f x = g y → p x = q y) →
      (xs.find? p).map f = (ys.find? q).map g
  | [], [], _, _ => rfl
  | [], _ :: _, same, _ => by cases same
  | _ :: _, [], same, _ => by cases same
  | x :: xs, y :: ys, same, agree => by
    simp only [List.map_cons, List.cons.injEq] at same
    have head := agree x List.mem_cons_self y List.mem_cons_self same.1
    simp only [List.find?_cons, ← head]
    cases p x
    · exact find_same same.2 fun a ha b hb =>
        agree a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    · exact congrArg some same.1

theorem once_eq {f : α → Nat} {xs : List α} (once : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs)
    (hy : y ∈ xs) (same : f x = f y) : x = y := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp hx with here | hx <;> rcases List.mem_cons.mp hy with there | hy
    · rw [here, there]
    · exact absurd (List.mem_map.mpr ⟨y, hy, by rw [← same, here]⟩) once.1
    · exact absurd (List.mem_map.mpr ⟨x, hx, by rw [same, there]⟩) once.1
    · exact ih once.2 hx hy

end Lists

section Lookups

variable {m : MachineOf Held} {k : Kernel} {t : List Open} {o : Open}

private theorem found_view {xs : Option Description} {d : Nat × Nat × String × String × Nat × Bool}
    (same : xs.map view = some d) : ∃ x, xs = some x ∧ view x = d := by
  cases xs with
  | none => cases same
  | some x => exact ⟨x, rfl, Option.some.inj same⟩

/-- What a slot's latest description is. -/
theorem Table.slot (table : Table m k t) {slot : String}
    (latest : t.reverse.find? (·.slot == slot) = some o) :
    ∃ d, description m slot = .ok d ∧ view d = o.view := by
  have := find_same (xs := m.descriptions.reverse) (ys := t.reverse) (f := view) (g := Open.view)
    (p := fun item => item.slot == slot && !item.closed) (q := (·.slot == slot))
    (by rw [List.map_reverse, List.map_reverse, table.same]) (by
      intro d _ o _ same
      simp only [view, Open.view, Prod.mk.injEq] at same
      simp [same.2.2.1, same.2.2.2.2.2])
  rw [latest] at this
  obtain ⟨d, found, same⟩ := found_view this
  exact ⟨d, by unfold description; rw [found], same⟩

/-- What a path leads to: an open description or none. -/
theorem Table.holders (table : Table m k t) (path : String) :
    (Held.holder m path).map view = (t.reverse.find? (·.path == own path)).map Open.view := by
  have := find_same (xs := m.descriptions.reverse) (ys := t.reverse) (f := view) (g := Open.view)
    (p := fun item => !item.closed && (Fvapi.Store.Held.entry m item).any (·.path == own path))
    (q := (·.path == own path))
    (by rw [List.map_reverse, List.map_reverse, table.same]) (by
      intro d _ o inside same
      simp only [view, Open.view, Prod.mk.injEq] at same
      have entry := table.entry o (List.mem_reverse.mp inside)
      unfold Fvapi.Store.Held.entry
      rw [same.1, entry, same.2.2.2.2.2]
      simp)
  exact this

/-- The latest description that was opened as a path. -/
theorem Table.holder (table : Table m k t) {path : String}
    (latest : t.reverse.find? (·.path == own path) = some o) :
    ∃ d, Held.holder m path = some d ∧ view d = o.view := by
  have := table.holders path
  rw [latest] at this
  exact found_view this

theorem Table.nothing (table : Table m k []) : k.held = [] := by
  cases h : k.held with
  | nil => rfl
  | cons a _ =>
    have := table.only a (by rw [h]; exact List.mem_cons_self)
    cases this

/-- The lock's holder is the entry that says so. -/
theorem Table.latched (table : Table m k t) (inside : o ∈ t) (flag : o.latched = true) :
    m.locked = some o.id ∧ k.locked = some o.file := by
  rcases table.lock with ⟨_, _, never⟩ | ⟨other, there, flag', mine, his⟩
  · exact absurd (flag.symm.trans (never o inside)) (by decide)
  · have same := once_eq table.once there inside
      (table.lone.only inside there (table.lone.slot inside flag) (table.lone.slot there flag'))
    subst same
    exact ⟨mine, his⟩

theorem Table.away (table : Table m k t) (inside : o ∈ t) (away : o.latched = false) :
    k.locked ≠ some o.file := by
  intro held
  rcases table.lock with ⟨_, his, _⟩ | ⟨other, there, flag, _, his⟩
  · rw [his] at held
    cases held
  · rw [his] at held
    have same := once_eq table.files there inside (Option.some.inj held)
    subst same
    exact absurd (flag.symm.trans away) (by decide)

/-- What no entry shows is not open. -/
theorem Table.unheld (table : Table m k t) {inode : Nat} (none' : ∀ o ∈ t, o.inode ≠ inode) :
    ∀ held ∈ k.held, held.inode ≠ inode := by
  intro h inside
  obtain ⟨o, there, same⟩ := List.mem_map.mp (table.only h inside)
  have found := table.held o there
  have mine := List.mem_of_find?_eq_some found
  have : h = ⟨o.file, o.inode, o.position⟩ := once_eq table.sole inside mine same.symm
  rw [this]
  exact none' o there

/-- A descriptor nobody holds is none of the table's. -/
theorem Table.free (table : Table m k t) {file : Nat} (free : k.descriptor file = none) :
    file ∉ t.map Open.file := by
  intro inside
  obtain ⟨o, there, rfl⟩ := List.mem_map.mp inside
  rw [table.held o there] at free
  cases free

end Lookups

section Changes

variable {m m' : MachineOf Held} {k k' : Kernel} {t : List Open} {o : Open}

/-- Nothing of the table changed. -/
theorem Table.keeps (table : Table m k t) (descriptions : m'.descriptions = m.descriptions)
    (persistence : m'.persistence.entries = m.persistence.entries)
    (next : m'.nextDescription = m.nextDescription) (lock : m'.locked = m.locked)
    (buffers : ∀ buffer ∈ m'.readBuffers, buffer.1 ∈ t.map Open.id)
    (held : k'.held = k.held) (locked : k'.locked = k.locked) : Table m' k' t where
  same := by rw [descriptions]; exact table.same
  entry o inside := by rw [persistence]; exact table.entry o inside
  fresh o inside := by rw [next]; exact table.fresh o inside
  once := table.once
  held o inside := by unfold Kernel.descriptor; rw [held]; exact table.held o inside
  only h inside := by rw [held] at inside; exact table.only h inside
  files := table.files
  lock := by rw [lock, locked]; exact table.lock
  lone := table.lone
  sole := by rw [held]; exact table.sole
  buffers := buffers

private theorem descriptor_append {held : List Descriptor} {file : Nat} {d : Descriptor}
    {new : Descriptor} (found : held.find? (fun h => h.file == file) = some d) :
    (held ++ [new]).find? (fun h => h.file == file) = some d := by
  rw [List.find?_append, found]
  rfl

/-- One more descriptor. -/
theorem Table.opens (table : Table m k t) {path slot role : String} {file inode value : Nat}
    (apart : Apart t slot role) (free : k.descriptor file = none)
    (took : Fvapi.Store.Held.opened m path slot role file = some (m', value))
    (held : k'.held = k.held ++ [⟨file, inode, 0⟩]) (locked : k'.locked = k.locked) :
    Table m' k' (t ++ [⟨m.nextDescription, file, slot, role, own path, inode, 0, none, false⟩]) :=
      by
  unfold Fvapi.Store.Held.opened at took
  split at took
  · cases took
  · cases took
    have kept : ∀ o ∈ t, (m.persistence.entries.filter fun known =>
        m.descriptions.any (·.id == known.id)).find? (·.id == o.id) =
        some ⟨o.id, o.path, o.facts⟩ := by
      intro o inside
      rw [List.find?_filter, ← table.entry o inside]
      refine NativeKernel.find_congr fun known _ => ?_
      by_cases same : known.id = o.id
      · have : m.descriptions.any (·.id == o.id) = true := by
          have there : o.view ∈ m.descriptions.map view := by
            rw [table.same]; exact List.mem_map_of_mem inside
          obtain ⟨d, held, seen⟩ := List.mem_map.mp there
          simp only [view, Open.view, Prod.mk.injEq] at seen
          exact List.any_eq_true.mpr ⟨d, held, by simp [seen.1]⟩
        rw [same, this]
        simp
      · simp [same]
    have none' : (m.persistence.entries.filter fun known =>
        m.descriptions.any (·.id == known.id)).find? (·.id == m.nextDescription) = none := by
      refine List.find?_eq_none.mpr fun known inside => ?_
      obtain ⟨d, own, same⟩ := List.any_eq_true.mp (List.mem_filter.mp inside).2
      have there : view d ∈ t.map Open.view := by
        rw [← table.same]; exact List.mem_map_of_mem own
      obtain ⟨o, inside, seen⟩ := List.mem_map.mp there
      simp only [view, Open.view, Prod.mk.injEq] at seen
      have := table.fresh o inside
      simp only [beq_iff_eq] at same ⊢
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, table.lone.opens apart rfl, ?_, ?_⟩
    · simp only [List.map_append, table.same]
      rfl
    · intro o inside
      rcases List.mem_append.mp inside with old | new
      · show List.find? _ (_ ++ _) = _
        rw [List.find?_append, kept o old]
        rfl
      · rw [List.mem_singleton.mp new]
        show List.find? _ (_ ++ _) = _
        rw [List.find?_append, none']
        simp only [Option.none_or, List.find?_cons, beq_self_eq_true, Option.some.injEq,
          Held.Entry.mk.injEq, true_and, and_true]
        rfl
    · intro o inside
      show o.id < m.nextDescription + 1
      rcases List.mem_append.mp inside with old | new
      · have := table.fresh o old
        omega
      · rw [List.mem_singleton.mp new]
        exact Nat.lt_succ_self _
    · rw [List.map_append, List.nodup_append]
      refine ⟨table.once, by simp, ?_⟩
      intro a ha b hb same
      obtain ⟨o, inside, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      have := table.fresh o inside
      omega
    · intro o inside
      unfold Kernel.descriptor
      rw [held]
      rcases List.mem_append.mp inside with old | new
      · exact descriptor_append (table.held o old)
      · rw [List.mem_singleton.mp new, List.find?_append]
        unfold Kernel.descriptor at free
        rw [free]
        simp
    · intro h inside
      rw [held] at inside
      rw [List.map_append]
      rcases List.mem_append.mp inside with old | new
      · exact List.mem_append_left _ (table.only h old)
      · rw [List.mem_singleton.mp new]
        exact List.mem_append_right _ (by simp)
    · rw [List.map_append, List.nodup_append]
      refine ⟨table.files, by simp, ?_⟩
      intro a ha b hb same
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      exact table.free free (hb ▸ same ▸ ha)
    · rw [locked]
      rcases table.lock with ⟨mine, his, never⟩ | ⟨o, inside, flag, mine, his⟩
      · refine .inl ⟨mine, his, fun o inside => ?_⟩
        rcases List.mem_append.mp inside with old | new
        · exact never o old
        · rw [List.mem_singleton.mp new]
      · exact .inr ⟨o, List.mem_append_left _ inside, flag, mine, his⟩
    · rw [held, List.map_append, List.nodup_append]
      refine ⟨table.sole, by simp, fun a ha b hb same => ?_⟩
      obtain ⟨h, inside, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      have := List.find?_eq_none.mp free h inside
      simp [same, hb] at this
    · intro buffer inside
      rw [List.map_append]
      exact List.mem_append_left _ (table.buffers buffer inside)

/-- One descriptor less. -/
theorem Table.closes (table : Table m k t) (inside : o ∈ t)
    (held : k'.held = k.held.filter fun h => h.file != o.file)
    (locked : k'.locked = k.locked.filter fun holder => holder != o.file) :
    Table (retireDescription m o.id) k' (t.filter fun other => other.id != o.id) where
  same := by
    show (m.descriptions.filter fun item => item.id != o.id).map view = _
    have : ∀ {xs : List Description} {ys : List Open}, xs.map view = ys.map Open.view →
        (xs.filter fun item => item.id != o.id).map view =
          (ys.filter fun other => other.id != o.id).map Open.view := by
      intro xs
      induction xs with
      | nil =>
        intro ys same
        cases ys with
        | nil => rfl
        | cons _ _ => cases same
      | cons x xs ih =>
        intro ys same
        cases ys with
        | nil => cases same
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at same
          have id : x.id = y.id := by
            have := same.1
            simp only [view, Open.view, Prod.mk.injEq] at this
            exact this.1
          simp only [List.filter_cons, id]
          split
          · simp only [List.map_cons, same.1, ih same.2]
          · exact ih same.2
    exact this table.same
  entry other there := table.entry other (List.mem_filter.mp there).1
  fresh other there := table.fresh other (List.mem_filter.mp there).1
  once := NativeKernel.sublist_once List.filter_sublist table.once
  held other there := by
    have there := List.mem_filter.mp there
    have apart : other.file ≠ o.file := fun same => by
      have := once_eq table.files there.1 inside same
      simp [this] at there
    unfold Kernel.descriptor
    rw [held, List.find?_filter, ← table.held other there.1]
    unfold Kernel.descriptor
    refine NativeKernel.find_congr fun h _ => ?_
    by_cases same : h.file = other.file
    · simp [same, apart]
    · simp [same]
  only h there := by
    rw [held] at there
    have there := List.mem_filter.mp there
    obtain ⟨other, own, same⟩ := List.mem_map.mp (table.only h there.1)
    refine List.mem_map.mpr ⟨other, List.mem_filter.mpr ⟨own, ?_⟩, same⟩
    simp only [bne_iff_ne, ne_eq] at there ⊢
    intro id
    exact there.2 (same ▸ congrArg Open.file (once_eq table.once own inside id))
  files := NativeKernel.sublist_once List.filter_sublist table.files
  lock := by
    rw [locked]
    show m.locked.filter (fun owner => owner != o.id) = none ∧ _ ∨ _
    rcases table.lock with ⟨mine, his, never⟩ | ⟨other, own, flag, mine, his⟩
    · exact .inl ⟨by rw [mine]; rfl, by rw [his]; rfl, fun other there =>
        never other (List.mem_filter.mp there).1⟩
    · by_cases same : other.id = o.id
      · have := once_eq table.once own inside same
        subst this
        refine .inl ⟨by rw [mine]; simp, by rw [his]; simp, fun one there => ?_⟩
        have there := List.mem_filter.mp there
        refine Bool.eq_false_iff.mpr fun latched => ?_
        have := table.lone.only own there.1 (table.lone.slot own flag)
          (table.lone.slot there.1 latched)
        simp [this] at there
      · refine .inr ⟨other, List.mem_filter.mpr ⟨own, by simpa using same⟩, flag, ?_, ?_⟩
        · show m.locked.filter (fun owner => owner != o.id) = _
          rw [mine]; simp [same]
        · have : other.file ≠ o.file := fun h => same (congrArg Open.id
            (once_eq table.files own inside h))
          rw [his]; simp [this]
  lone := table.lone.fewer fun other there => (List.mem_filter.mp there).1
  sole := by rw [held]; exact NativeKernel.sublist_once List.filter_sublist table.sole
  buffers buffer there := by
    have there := List.mem_filter.mp there
    obtain ⟨other, own, same⟩ := List.mem_map.mp (table.buffers buffer there.1)
    exact List.mem_map.mpr ⟨other, List.mem_filter.mpr ⟨own, by rw [same]; exact there.2⟩, same⟩

/-- The table without its latest entry. -/
theorem Table.closes_last {s : List Open} (table : Table m k (s ++ [o]))
    (held : k'.held = k.held.filter fun h => h.file != o.file)
    (locked : k'.locked = k.locked.filter fun holder => holder != o.file) :
    Table (retireDescription m o.id) k' s := by
  have := table.closes (o := o) (List.mem_append_right _ List.mem_cons_self) held locked
  rw [List.filter_append] at this
  have last : [o].filter (fun other => other.id != o.id) = [] := by simp
  have rest : s.filter (fun other => other.id != o.id) = s := by
    refine List.filter_eq_self.mpr fun other inside => ?_
    have once := table.once
    rw [List.map_append, List.nodup_append] at once
    have := once.2.2 other.id (List.mem_map_of_mem inside) o.id (by simp)
    simpa using this
  rwa [last, rest, List.append_nil] at this

/-- The facts of the latest entry told. -/
theorem Table.tells {s : List Open} (table : Table m k (s ++ [o])) {found : Description}
    (here : view found = o.view) (facts : Files.Facts) :
    Table (Fvapi.Store.Held.identified m found facts) k (s ++ [{ o with facts := some facts }]) :=
      by
  have id : found.id = o.id := by
    simp only [view, Open.view, Prod.mk.injEq] at here
    exact here.1
  have ids : (s ++ [{ o with facts := some facts }]).map Open.id = (s ++ [o]).map Open.id := by
    simp
  have apart : ∀ other ∈ s, other.id ≠ o.id := by
    intro other inside
    have once := table.once
    rw [List.map_append, List.nodup_append] at once
    exact once.2.2 other.id (List.mem_map_of_mem inside) o.id (by simp)
  have told : ∀ id : Nat, (Fvapi.Store.Held.identified m found facts).persistence.entries.find?
      (·.id == id) = (m.persistence.entries.find? (·.id == id)).map fun item =>
        if item.id = found.id then { item with facts := some facts } else item := by
    intro id
    show List.find? _ (List.map _ _) = _
    rw [List.find?_map]
    congr 1
    refine NativeKernel.find_congr fun item _ => ?_
    show ((if _ then _ else _ : Held.Entry).id == id) = _
    split <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, table.lone.same (by simp [Open.mark]), table.sole, ?_⟩
  · have : (Fvapi.Store.Held.identified m found facts).descriptions.map view =
        m.descriptions.map view := by
      show List.map view (List.map _ _) = _
      rw [List.map_map]
      refine List.map_congr_left fun item _ => ?_
      show view (if _ then _ else _) = _
      split <;> rfl
    rw [this, table.same]
    simp [Open.view]
  · intro other inside
    rw [told]
    rcases List.mem_append.mp inside with old | new
    · rw [table.entry other (List.mem_append_left _ old)]
      simp [id, apart other old]
    · rw [List.mem_singleton.mp new]
      have := table.entry o (List.mem_append_right _ List.mem_cons_self)
      rw [this]
      simp [id]
  · intro other inside
    show other.id < m.nextDescription
    have : other.id ∈ (s ++ [o]).map Open.id := by rw [← ids]; exact List.mem_map_of_mem inside
    obtain ⟨old, there, same⟩ := List.mem_map.mp this
    rw [← same]
    exact table.fresh old there
  · rw [ids]; exact table.once
  · intro other inside
    rcases List.mem_append.mp inside with old | new
    · exact table.held other (List.mem_append_left _ old)
    · rw [List.mem_singleton.mp new]
      exact table.held o (List.mem_append_right _ List.mem_cons_self)
  · intro h inside
    have := table.only h inside
    simpa using this
  · have := table.files
    simpa using this
  · rcases table.lock with ⟨mine, his, never⟩ | ⟨other, inside, flag, mine, his⟩
    · refine .inl ⟨mine, his, fun other inside => ?_⟩
      rcases List.mem_append.mp inside with old | new
      · exact never other (List.mem_append_left _ old)
      · rw [List.mem_singleton.mp new]
        exact never o (List.mem_append_right _ List.mem_cons_self)
    · rcases List.mem_append.mp inside with old | new
      · exact .inr ⟨other, List.mem_append_left _ old, flag, mine, his⟩
      · rw [List.mem_singleton.mp new] at flag mine his
        exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, flag, mine, his⟩
  · intro buffer inside
    rw [ids]
    exact table.buffers buffer inside

/-- The latest entry read or written on. -/
theorem Table.moves {s : List Open} (table : Table m k (s ++ [o])) (count : Nat)
    (descriptions : m'.descriptions.map view = (m.descriptions.map fun item =>
      if item.id = o.id then { item with position := item.position + count } else item).map view)
    (persistence : m'.persistence.entries = m.persistence.entries)
    (next : m'.nextDescription = m.nextDescription) (lock : m'.locked = m.locked)
    (buffers : ∀ buffer ∈ m'.readBuffers, buffer.1 ∈ (s ++ [o]).map Open.id)
    (held : k'.held = k.held.map fun held =>
      if held.file = o.file then { held with position := held.position + count } else held)
    (locked : k'.locked = k.locked) :
    Table m' k' (s ++ [{ o with position := o.position + count }]) := by
  have ids : (s ++ [{ o with position := o.position + count }]).map Open.id =
      (s ++ [o]).map Open.id := by simp
  have apart : ∀ other ∈ s, other.id ≠ o.id := by
    intro other inside
    have once := table.once
    rw [List.map_append, List.nodup_append] at once
    exact once.2.2 other.id (List.mem_map_of_mem inside) o.id (by simp)
  have other_file : ∀ other ∈ s, other.file ≠ o.file := by
    intro other inside
    have once := table.files
    rw [List.map_append, List.nodup_append] at once
    exact once.2.2 other.file (List.mem_map_of_mem inside) o.file (by simp)
  have descriptor : ∀ file : Nat, k'.descriptor file = (k.descriptor file).map fun held =>
      if held.file = o.file then { held with position := held.position + count } else held := by
    intro file
    unfold Kernel.descriptor
    rw [held, List.find?_map]
    congr 1
    refine NativeKernel.find_congr fun item _ => ?_
    show ((if _ then _ else _ : Descriptor).file == file) = _
    split <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, table.lone.same (by simp [Open.mark]), ?_, ?_⟩
  · rw [descriptions, List.map_map]
    have : ∀ {xs : List Description} {ys : List Open}, xs.map view = ys.map Open.view →
        xs.map (view ∘ fun item : Description =>
          if item.id = o.id then { item with position := item.position + count } else item) =
        ys.map (Open.view ∘ fun item : Open =>
          if item.id = o.id then { item with position := item.position + count } else item) := by
      intro xs
      induction xs with
      | nil => intro ys same; cases ys with
        | nil => rfl
        | cons _ _ => cases same
      | cons x xs ih => intro ys same; cases ys with
        | nil => cases same
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at same ⊢
          refine ⟨?_, ih same.2⟩
          have here := same.1
          simp only [view, Open.view, Prod.mk.injEq] at here
          simp only [Function.comp_apply, here.1]
          split <;> simp [view, Open.view, here]
    rw [this table.same, List.map_append, List.map_append]
    congr 1
    · refine List.map_congr_left fun other inside => ?_
      simp only [Function.comp_apply, apart other inside, ↓reduceIte]
    · simp
  · intro other inside
    rw [persistence]
    rcases List.mem_append.mp inside with old | new
    · exact table.entry other (List.mem_append_left _ old)
    · rw [List.mem_singleton.mp new]
      exact table.entry o (List.mem_append_right _ List.mem_cons_self)
  · intro other inside
    rw [next]
    have : other.id ∈ (s ++ [o]).map Open.id := by rw [← ids]; exact List.mem_map_of_mem inside
    obtain ⟨old, there, same⟩ := List.mem_map.mp this
    rw [← same]
    exact table.fresh old there
  · rw [ids]; exact table.once
  · intro other inside
    rw [descriptor]
    rcases List.mem_append.mp inside with old | new
    · rw [table.held other (List.mem_append_left _ old)]
      simp [other_file other old]
    · rw [List.mem_singleton.mp new, table.held o (List.mem_append_right _ List.mem_cons_self)]
      simp
  · intro h inside
    rw [held] at inside
    obtain ⟨old, there, rfl⟩ := List.mem_map.mp inside
    have := table.only old there
    split <;> simpa using this
  · have := table.files
    simpa using this
  · rw [lock, locked]
    rcases table.lock with ⟨mine, his, never⟩ | ⟨other, inside, flag, mine, his⟩
    · refine .inl ⟨mine, his, fun other inside => ?_⟩
      rcases List.mem_append.mp inside with old | new
      · exact never other (List.mem_append_left _ old)
      · rw [List.mem_singleton.mp new]
        exact never o (List.mem_append_right _ List.mem_cons_self)
    · rcases List.mem_append.mp inside with old | new
      · exact .inr ⟨other, List.mem_append_left _ old, flag, mine, his⟩
      · rw [List.mem_singleton.mp new] at flag mine his
        exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, flag, mine, his⟩
  · have files : (k.held.map fun held => if held.file = o.file then
        { held with position := held.position + count } else held).map Descriptor.file =
          k.held.map Descriptor.file := by
      rw [List.map_map]
      refine List.map_congr_left fun h _ => ?_
      show (if _ then _ else _ : Descriptor).file = _
      split <;> rfl
    rw [held, files]
    exact table.sole
  · rw [ids]; exact buffers

/-- The lock taken through the latest entry. -/
theorem Table.latches {s : List Open} (table : Table m k (s ++ [o])) (slot : o.slot = "lock")
    (free : k.locked = none) :
    Table { m with locked := some o.id } { k with locked := some o.file }
      (s ++ [{ o with latched := true }]) := by
  have never : ∀ other ∈ s ++ [o], other.latched = false := by
    rcases table.lock with ⟨_, _, never⟩ | ⟨_, _, _, _, his⟩
    · exact never
    · rw [free] at his
      cases his
  have ids : (s ++ [{ o with latched := true }]).map Open.id = (s ++ [o]).map Open.id := by simp
  have back : ∀ other ∈ s ++ [{ o with latched := true }], ∃ old ∈ s ++ [o],
      old.id = other.id ∧ old.file = other.file ∧ old.path = other.path ∧
        old.inode = other.inode ∧ old.position = other.position ∧ old.facts = other.facts := by
    intro other inside
    rcases List.mem_append.mp inside with old | new
    · exact ⟨other, List.mem_append_left _ old, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [List.mem_singleton.mp new]
      exact ⟨o, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, table.sole, ?_⟩
  · have := table.same
    simpa [Open.view] using this
  · intro other inside
    obtain ⟨old, there, id, _, path, _, _, facts⟩ := back other inside
    rw [← id, ← path, ← facts]
    exact table.entry old there
  · intro other inside
    obtain ⟨old, there, id, _⟩ := back other inside
    rw [← id]
    exact table.fresh old there
  · rw [ids]; exact table.once
  · intro other inside
    obtain ⟨old, there, _, file, _, inode, position, _⟩ := back other inside
    rw [← file, ← inode, ← position]
    exact table.held old there
  · intro h inside
    have := table.only h inside
    simpa using this
  · have := table.files
    simpa using this
  · exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl⟩
  · have role : o.role = "lock" :=
      (table.lone.role (List.mem_append_right _ List.mem_cons_self)).mp slot
    have alone : ∀ other ∈ s, other.slot ≠ "lock" := by
      intro other inside named
      have same := table.lone.only (List.mem_append_right _ List.mem_cons_self)
        (List.mem_append_left _ inside) slot named
      have once := table.once
      rw [List.map_append, List.nodup_append] at once
      exact once.2.2 other.id (List.mem_map_of_mem inside) o.id (by simp) same
    have marks : (s ++ [{ o with latched := true }]).map Open.mark =
        s.map Open.mark ++ [(o.id, o.slot, o.role, true)] := by simp [Open.mark]
    intro a inside
    rw [marks] at inside ⊢
    rcases List.mem_append.mp inside with old | new
    · obtain ⟨other, there, rfl⟩ := List.mem_map.mp old
      obtain ⟨pair, named, _⟩ := table.lone other.mark
        (List.mem_map_of_mem (List.mem_append_left _ there))
      exact ⟨pair, named, fun is => absurd is (alone other there)⟩
    · rw [List.mem_singleton.mp new]
      refine ⟨⟨fun _ => role, fun _ => slot⟩, fun _ => slot, fun _ b there is => ?_⟩
      rcases List.mem_append.mp there with old | new
      · obtain ⟨other, own, rfl⟩ := List.mem_map.mp old
        exact absurd is (alone other own)
      · exact List.mem_singleton.mp new
  · intro buffer inside
    rw [ids]
    exact table.buffers buffer inside

end Changes

end FvapiProof.Store.CrashTable
