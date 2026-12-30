import FvapiProof.Store.CrashPublication

open private Fvapi.Store.ModelIO.closeFailed Fvapi.Store.ModelIO.callFailure
  Fvapi.Store.ModelIO.updateCount from Fvapi.Store.ModelIO

/-! U4B, B5: every descriptor given back (contract `docs/contracts/U4B-native.md` § 4, O8). A run
that fails closes what it opened, a store that closes closes all of it: each close is asked once, of
an open descriptor, + the disk stays what it is. `Alive` = what an open descriptor shows is there.
-/
namespace FvapiProof.Store.CrashClose

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Legal after opened made)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashDisk FvapiProof.Store.CrashStore

/-- The trusted parent is there, + what each open descriptor shows. -/
structure Alive (k : Kernel) : Prop where
  parent : (k.disk.live.inode k.disk.parent).isSome = true
  held : ∀ held ∈ k.held, (k.disk.live.inode held.inode).isSome = true

section Alive

variable {k k' : Kernel} {call : FvapiSpec.StoreNative.Call} {answer : FvapiSpec.StoreNative.Reply}
  {p : Disk}

theorem after_alive (alive : Alive k) (inside : k' ∈ after k call answer) : Alive k' := by
  have change := after_change inside
  have here : ∀ id, (k.disk.live.inode id).isSome = true →
      (k'.disk.live.inode id).isSome = true := fun id live => (change_live change live).1
  refine ⟨by rw [(change_live change alive.parent).2]; exact here _ alive.parent, ?_⟩
  clear change
  have same : k'.held = k.held →
      ∀ held ∈ k'.held, (k'.disk.live.inode held.inode).isSome = true := fun is held member =>
    here _ (alive.held held (is ▸ member))
  have more : ∀ {next : Kernel} {file inode : Nat}, next.held = k.held →
      (next.disk.live.inode inode).isSome = true → k' ∈ opened next file inode →
      ∀ held ∈ k'.held, (k'.disk.live.inode held.inode).isSome = true := by
    intro next file inode is live inside held member
    unfold opened at inside
    split at inside
    · cases inside
    · have := List.mem_singleton.mp inside
      subst this
      rcases List.mem_append.mp member with old | new
      · exact here _ (alive.held held (is ▸ old))
      · rw [List.mem_singleton.mp new]
        exact live
  have advanced : ∀ {next : Kernel} {file count : Nat}, next.held = k.held →
      ∀ held ∈ (FvapiSpec.StoreNative.advanced next file count).held,
        (k.disk.live.inode held.inode).isSome = true := by
    intro next file count is held member
    obtain ⟨old, was, rfl⟩ := List.mem_map.mp member
    have := alive.held old (is ▸ was)
    split <;> exact this
  unfold after at inside
  split at inside
  · cases inside
  · split at inside
    · cases inside
    · have := List.mem_singleton.mp inside
      subst this
      exact fun held member => here _ (alive.held held (List.mem_filter.mp member).1)
  · split at inside
    · cases inside
    · have := List.mem_singleton.mp inside
      subst this
      exact fun held member => here _ (alive.held held (List.mem_filter.mp member).1)
  · have := List.mem_singleton.mp inside
    subst this
    exact same rfl
  · rcases List.mem_cons.mp inside with rfl | some'
    · exact same rfl
    · obtain ⟨_, _, done⟩ := List.mem_filterMap.mp some'
      exact same (put_held done).1
  · rcases List.mem_cons.mp inside with rfl | changed
    · exact same rfl
    · exact same (renamed_held (Option.mem_toList.mp changed)).1
  · exact more rfl alive.parent inside
  · split at inside
    · next node found =>
      split at inside
      · refine more rfl ?_ inside
        obtain ⟨folder, _, rest⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨id, _, live⟩ := Option.bind_eq_some_iff.mp rest
        rw [(NativeKernel.inode_some live).2, live]
        rfl
      · cases inside
    · cases inside
  · split at inside
    · next next' found =>
      refine more (renamed_held found).1 ?_ inside
      simp only [FvapiSpec.StoreNative.renamed, Option.bind_eq_bind, Option.bind_eq_some_iff]
        at found
      obtain ⟨folder, _, rest⟩ := found
      split at rest
      · cases rest
      · cases rest
        rw [(made_disk _ _ _ _).1]
        show ((FvapiSpec.Store.replaceInode k.disk.live _).inode k.next).isSome = true
        rw [inode_replace, ite_eq_left rfl]
        rfl
    · cases inside
  · exact same (renamed_held (Option.mem_toList.mp inside)).1
  · exact same (renamed_held (Option.mem_toList.mp inside)).1
  · exact same (renamed_held (Option.mem_toList.mp inside)).1
  · exact same (renamed_held (Option.mem_toList.mp inside)).1
  · exact same (renamed_held (Option.mem_toList.mp inside)).1
  · split at inside
    · split at inside
      · have := List.mem_singleton.mp inside
        subst this
        exact same rfl
      · cases inside
    · cases inside
  · split at inside
    · split at inside
      · have := List.mem_singleton.mp inside
        subst this
        exact advanced rfl
      · cases inside
    · cases inside
  · split at inside
    · cases inside
    · split at inside
      · have := List.mem_singleton.mp inside
        subst this
        exact same rfl
      · obtain ⟨_, done, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
        exact fun held member => here _
          (advanced (put_held (honest := k.honest) done).1 held member)
  · split at inside
    · have := List.mem_singleton.mp inside
      subst this
      exact same (by split <;> rfl)
    · cases inside
  · split at inside
    · cases inside
    · have := List.mem_singleton.mp inside
      subst this
      exact same rfl
  · split at inside
    · have := List.mem_singleton.mp inside
      subst this
      exact same rfl
    · cases inside
  · cases inside

/-- What an open descriptor of the table shows. -/
theorem Alive.node {I : Disk → Prop} {m : MachineOf Held} {t : List Open} (alive : Alive k)
    (at' : At I m k t) {o : Open} (inside : o ∈ t) : (k.node o.file).isSome = true := by
  have found := at'.table.held o inside
  have live := alive.held _ (List.mem_of_find?_eq_some found)
  unfold FvapiSpec.StoreNative.Kernel.node
  rw [found]
  exact live

/-- What no answer takes away stays all along a run. -/
theorem keeps_along {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
    {good done : MachineOf Held → Kernel → Prop}
    {P : Kernel → Prop} (kept : ∀ {k k' : Kernel} {call : FvapiSpec.StoreNative.Call}
      {answer : FvapiSpec.StoreNative.Reply}, P k → k' ∈ after k call answer → P k')
    {m : MachineOf Held} {k : Kernel} (holds : P k) (keeps : Keeps hash sick ask good done m k) :
    Keeps hash sick ask (fun m k => good m k ∧ P k) (fun m k => done m k ∧ P k) m k := by
  induction keeps with
  | reach reached => exact .reach ⟨reached, holds⟩
  | on going here fine works _ ih =>
    refine .on going ⟨here, holds⟩ fine works fun m' k' turn => ih m' k' turn ?_
    cases turn with
    | inner _ _ _ _ => exact holds
    | call _ _ _ _ inside _ _ => exact kept holds inside

end Alive

section Lists

/-- One item apart, where every key is there once. -/
theorem once_perm {o : Open} : ∀ {t : List Open}, (t.map Open.id).Nodup → o ∈ t →
    t.Perm (o :: t.filter fun other => other.id != o.id)
  | x :: t, once, inside => by
    have once := List.nodup_cons.mp once
    rcases List.mem_cons.mp inside with rfl | inside
    · rw [List.filter_cons_of_neg (by simp)]
      rw [List.filter_eq_self.mpr fun other member => by
        simp only [bne_iff_ne, ne_eq]
        exact fun same => once.1 (same ▸ List.mem_map.mpr ⟨other, member, rfl⟩)]
    · have other : x.id ≠ o.id := fun same => once.1 (same ▸ List.mem_map.mpr ⟨o, inside, rfl⟩)
      rw [List.filter_cons_of_pos (by simpa using other)]
      exact ((once_perm once.2 inside).cons x).trans (.swap _ _ _)

theorem parted_by {α : Type} {f g h : α → Bool} (one : ∀ x, f x = true ∧ g x = false ∧ h x = false ∨
    f x = false ∧ g x = true ∧ h x = false ∨ f x = false ∧ g x = false ∧ h x = true) :
    ∀ (xs : List α), (xs.filter f ++ xs.filter g ++ xs.filter h).Perm xs
  | [] => .refl _
  | x :: xs => by
    have rest := parted_by one xs
    rcases one x with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      simp only [List.filter_cons, a, b, c, ↓reduceIte, Bool.false_eq_true]
    · exact rest.cons x
    · exact (List.perm_middle.append_right _).trans (rest.cons x)
    · exact List.perm_middle.trans (rest.cons x)

/-- The order in which descriptors are closed: the others, the directories the store lives in, the
lock: each once. -/
theorem parted (items : List Description) :
    ((items.filter fun item => item.role ∉ ["lock", "root", "root_parent"]) ++
      (items.filter fun item => item.role ∈ ["root", "root_parent"]) ++
      items.filter fun item => item.role == "lock").Perm items := by
  refine parted_by (fun item => ?_) items
  by_cases lock : item.role = "lock"
  · rw [lock]
    exact .inr (.inr ⟨by decide, by decide, by decide⟩)
  · by_cases root : item.role ∈ ["root", "root_parent"]
    · refine .inr (.inl ⟨?_, by simpa using root, by simpa using lock⟩)
      exact decide_eq_false fun not => not (List.mem_cons_of_mem _ root)
    · refine .inl ⟨?_, by simpa using root, by simpa using lock⟩
      simp only [decide_eq_true_eq, List.mem_cons, not_or]
      exact ⟨lock, by simpa using root⟩

end Lists

section Closes

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Closes ask]
  {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop} {rest : List Instruction} {k : Kernel}

/-- A close that fails while the run is failing already: the descriptor is gone, the rest goes on.
-/
theorem settle_shut {m : MachineOf Held} {slot role : String} {id count code : Nat}
    {d : Description} (known : description m slot = .ok d) (failed : m.primaryError.isSome = true) :
    ∃ secondary, plain (@settle Held (Held.world hash) m (.close slot) id count role
        (.error (.io (callName (.close slot)) (.errno code) none))) =
      plain { retireDescription m d.id with secondaryError := secondary } ∧
      Then (@settle Held (Held.world hash) m (.close slot) id count role
        (.error (.io (callName (.close slot)) (.errno code) none))) m.program := by
  letI := Held.world hash
  obtain ⟨counts, counted⟩ := plain_count hash m (callName (.close slot)) role (some false)
  have closed : Fvapi.Store.ModelIO.closeFailed { m with counts } (.close slot) =
      retireDescription { m with counts } d.id := by
    have : (description { m with counts } slot).toOption = some d := by
      show (description m slot).toOption = some d
      rw [known]
      rfl
    unfold Fvapi.Store.ModelIO.closeFailed
    dsimp only
    rw [this]
  have failed' : (retireDescription { m with counts } d.id).primaryError.isSome = true := failed
  have way : ∃ secondary faults, Fvapi.Store.ModelIO.callFailure m (.close slot) id count role
      (.io (callName (.close slot)) (.errno code) none) =
      { retireDescription { m with counts } d.id with
        nextCall := id + 1, secondaryError := secondary, faults := faults
        program := .afterError id (callName (.close slot)) role count
          (World.errnoOf m (.close slot) (.io (callName (.close slot)) (.errno code) none)) ::
            m.program } := by
    unfold Fvapi.Store.ModelIO.callFailure
    simp only [counted, closed]
    rw [ite_eq_left failed']
    exact ⟨_, _, rfl⟩
  obtain ⟨secondary, faults, way⟩ := way
  show ∃ secondary, plain (Fvapi.Store.ModelIO.callFailure m (.close slot) id count role _) = _ ∧
    Then (Fvapi.Store.ModelIO.callFailure m (.close slot) id count role _) _
  rw [way]
  exact ⟨secondary, rfl, _, .afterError, rfl⟩

/-- One close, of the latest descriptor of its slot. It is asked once: whatever the kernel answers
the descriptor is gone; an errno ends a run that was sound so far. -/
theorem shut_keeps {t : List Open} {slot : String} {o : Open}
    (latest : t.reverse.find? (·.slot == slot) = some o) (there : (k.node o.file).isSome = true)
    (last : o.latched = true → ∀ other ∈ t, other.id = o.id) {m : MachineOf Held}
    (at' : At I m k t)
    (head : m.program = .before (.close slot) :: rest)
    (next : ∀ (m' : MachineOf Held), m'.primaryError = m.primaryError →
      m'.program = rest →
      At I m' { k with
        held := k.held.filter fun h => h.file != o.file
        locked := k.locked.filter fun holder => holder != o.file }
          (t.filter fun other => other.id != o.id) →
      Keeps hash sick ask (Good I) done m' { k with
        held := k.held.filter fun h => h.file != o.file
        locked := k.locked.filter fun holder => holder != o.file }) :
    Keeps hash sick ask (Good I) done m k := by
  have inside' : o ∈ t := List.mem_reverse.mp (List.mem_of_find?_eq_some latest)
  obtain ⟨d, found, seen⟩ := at'.table.slot latest
  simp only [view, Open.view, Prod.mk.injEq] at seen
  have legal : Legal k (callOf (.close o.file)) := by
    show (k.kind o.file).isSome
    unfold FvapiSpec.StoreNative.Kernel.kind
    rw [Option.isSome_map]
    exact there
  refine call_keeps (libc := .close o.file) head rfl (fun m' same => ⟨_, at'.same same⟩) ?_ ?_
    (.inr (CrashServed.legal_served legal rfl)) ?_
  · show ((description m slot).toOption.map fun found => Files.Call.close found.fd) = _
    rw [found]
    exact congrArg (fun fd => some (Files.Call.close fd)) seen.2.1
  · refine ⟨legal, fun holds held member => ?_, Closes.close _ _, .inl trivial⟩
    · cases latched : o.latched with
      | false => exact absurd holds (at'.table.away inside' latched)
      | true =>
        obtain ⟨other, own, same⟩ := List.mem_map.mp (at'.table.only held member)
        rw [← same, once_eq at'.table.once own inside' (last latched other own)]
  intro m1 reply k' result id count role same program retries inside well took
  have table1 := same_table same at'.table
  have found1 : description m1 slot = .ok d := by
    rw [← found]
    exact same_of same (fun m => description m slot) fun _ => rfl
  have primary1 : m1.primaryError = m.primaryError :=
    same_of same MachineOf.primaryError fun _ => rfl
  have now : At I (retireDescription m1 o.id) { k with
      held := k.held.filter fun h => h.file != o.file
      locked := k.locked.filter fun holder => holder != o.file }
        (t.filter fun other => other.id != o.id) :=
    ⟨at'.whole, at'.holds, table1.closes inside' rfl rfl⟩
  have held : (k.descriptor o.file).isNone = false := by
    rw [at'.table.held o inside']; rfl
  cases reply with
  | done =>
    have : result = .ok (retireDescription m1 o.id, 0) := by
      obtain ⟨d', is, same'⟩ := Option.map_eq_some_iff.mp took
      have is : (description m1 slot).toOption = some d' := is
      rw [found1] at is
      cases is
      rw [← same', seen.1]
    subst this
    simp only [replyOf, callOf, after, held, Bool.false_eq_true, ↓reduceIte,
      List.mem_singleton] at inside
    subst inside
    have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role)
      (before := m1) (m := retireDescription m1 o.id) (value := 0) (c := .close slot) trivial
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    exact next m2
      ((same_of (same2.trans settled.1) MachineOf.primaryError fun _ => rfl).trans primary1)
      (program2.trans program) (now.same (same2.trans settled.1))
  | errno code =>
    cases code with
    | zero => cases took
    | succ code =>
    have : result = .error (.io (callName (.close slot)) (.errno (code + 1)) none) :=
      (Option.some.inj took).symm
    subst this
    simp only [replyOf, callOf, after, held, Bool.false_eq_true, ↓reduceIte,
      List.mem_singleton] at inside
    subst inside
    have retired : Fvapi.Store.ModelIO.closeFailed m1 (.close slot) =
        retireDescription m1 o.id := by
      have known : (description m1 slot).toOption = some d := by rw [found1]; rfl
      unfold Fvapi.Store.ModelIO.closeFailed
      dsimp only
      rw [known, ← seen.1]
    cases first : m.primaryError with
    | none =>
      have way := settle_failed (hash := hash) (id := id) (count := count) (role := role)
        (code := code + 1) (c := .close slot) rfl (primary1.trans first)
      generalize @settle Held (Held.world hash) m1 (.close slot) id count role _ = s' at way ⊢
      cases way with
      | ends is after' =>
        exact ends_keeps (well.elim (fun h => h) fun h => h.elim) now (is.trans (by rw [retired]))
          after'
      | again _ once => cases once
      | existing is => cases is
      | taken is => cases is
      | reused is => cases is
    | some error =>
      obtain ⟨secondary, is, i, hook, program'⟩ := settle_shut (hash := hash) (id := id)
        (count := count) (role := role) (code := code + 1) found1 (by rw [primary1, first]; rfl)
      have now2 : At I { retireDescription m1 d.id with secondaryError := secondary } { k with
          held := k.held.filter fun h => h.file != o.file
          locked := k.locked.filter fun holder => holder != o.file }
            (t.filter fun other => other.id != o.id) := by
        rw [seen.1]
        exact ⟨now.whole, now.holds, now.table.keeps rfl rfl rfl rfl now.table.buffers rfl rfl⟩
      refine hook_keeps hook program' ⟨_, now2.same is⟩ fun m2 same2 program2 _ => ?_
      exact next m2
        ((same_of (same2.trans is) MachineOf.primaryError fun _ => rfl).trans primary1)
        (program2.trans program) (now2.same (same2.trans is))
  | _ => cases took

/-- The lock's slot comes last + nothing stays open behind it. -/
def Last (slots : List String) (t : List Open) : Prop :=
  ∀ before slot after, slots = before ++ slot :: after →
    (∃ o ∈ t, o.latched = true ∧ o.slot = slot) → after = [] ∧ slots.length = t.length

/-- A list of closes: each finds a descriptor of its slot, as long as there are as many. -/
theorem shuts_keeps : ∀ (slots : List String) {t : List Open} {m : MachineOf Held}
    {k : Kernel}, (∀ slot, slots.count slot ≤ (t.map Open.slot).count slot) → Last slots t →
    At I m k t →
    Alive k → m.program = slots.map (fun slot => .before (.close slot)) ++ rest →
    (∀ (m' : MachineOf Held) (k' : Kernel) (t' : List Open),
      m'.primaryError = m.primaryError → m'.program = rest → k'.disk = k.disk → k'.next = k.next →
      k'.honest = k.honest → At I m' k' t' → t'.length + slots.length = t.length →
      (∀ o ∈ t, o.slot ∉ slots → o ∈ t') →
      Keeps hash sick ask (Good I) done m' k') → Keeps hash sick ask (Good I) done m k
  | [], t, m, k, _, _, at', _, head, next =>
    next m k t rfl head rfl rfl rfl at' rfl fun _ inside _ => inside
  | slot :: slots, t, m, k, counts, ends, at', alive, head, next => by
    have some' : 0 < (t.map Open.slot).count slot := by
      have := counts slot
      rw [List.count_cons_self] at this
      omega
    obtain ⟨o, latest⟩ : ∃ o, t.reverse.find? (·.slot == slot) = some o := by
      obtain ⟨o, inside, same⟩ := List.mem_map.mp (List.count_pos_iff.mp some')
      cases found : t.reverse.find? (·.slot == slot) with
      | some o => exact ⟨o, rfl⟩
      | none =>
        have := List.find?_eq_none.mp found o (List.mem_reverse.mpr inside)
        simp [same] at this
    have inside : o ∈ t := List.mem_reverse.mp (List.mem_of_find?_eq_some latest)
    have named : o.slot = slot := by simpa using List.find?_some latest
    have perm := once_perm at'.table.once inside
    have last : o.latched = true → ∀ other ∈ t, other.id = o.id := by
      intro latched other there
      obtain ⟨rfl, count⟩ := ends [] slot slots rfl ⟨o, inside, latched, named⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp count.symm
      rw [List.mem_singleton.mp there, List.mem_singleton.mp inside]
    refine shut_keeps latest (alive.node at' inside) last at' head
      fun m1 primary1 program1 at1 => ?_
    refine shuts_keeps slots (fun other => ?_) (fun before slot' after is there => ?_) at1
      ⟨alive.parent, fun held member =>
      alive.held held (List.mem_filter.mp member).1⟩ program1 fun m2 k2 t2 primary2
        program2 disk2 next2 honest2 at2 count2 stay2 =>
          next m2 k2 t2 (primary2.trans primary1) program2 disk2 next2
            honest2 at2 (by
              have := perm.length_eq
              simp only [List.length_cons] at this ⊢
              omega) fun x own other => stay2 x (List.mem_filter.mpr ⟨own, by
                simp only [bne_iff_ne, ne_eq]
                intro same
                rw [once_eq at'.table.once own inside same, named] at other
                exact other List.mem_cons_self⟩) fun later =>
                  other (List.mem_cons_of_mem _ later)
    · have here := counts other
      rw [(perm.map Open.slot).count_eq, List.map_cons, named, List.count_cons, List.count_cons]
        at here
      omega
    · obtain ⟨o', own, latched, same⟩ := there
      obtain ⟨none', count⟩ := ends (slot :: before) slot' after (by rw [is]; rfl)
        ⟨o', (List.mem_filter.mp own).1, latched, same⟩
      have := perm.length_eq
      simp only [List.length_cons] at this count
      exact ⟨none', by omega⟩

/-- The slots of a table are those of the machine's descriptions, all of them open. -/
theorem slots_same {m : MachineOf Held} {t : List Open} (table : Table m k t) :
    m.descriptions.map Description.slot = t.map Open.slot ∧
      ∀ item ∈ m.descriptions, item.closed = false := by
  constructor
  · have := congrArg (List.map fun view : Nat × Nat × String × String × Nat × Bool =>
      view.2.2.1) table.same
    simpa only [List.map_map, Function.comp_def, view, Open.view] using this
  · intro item inside
    have : view item ∈ t.map Open.view := table.same ▸ List.mem_map.mpr ⟨item, inside, rfl⟩
    obtain ⟨o, _, same⟩ := List.mem_map.mp this
    exact (congrArg (fun view : Nat × Nat × String × String × Nat × Bool => view.2.2.2.2.2)
      same).symm

/-- In the order of a teardown the lock comes last. -/
theorem lock_last {live : List Description}
    (pair : ∀ item ∈ live, item.slot = "lock" ↔ item.role = "lock")
    (few : (live.map Description.slot).count "lock" ≤ 1) {before after : List String}
    (is : ((live.filter fun item => item.role ∉ ["lock", "root", "root_parent"]) ++
      (live.filter fun item => item.role ∈ ["root", "root_parent"]) ++
      live.filter fun item => item.role == "lock").map Description.slot =
        before ++ "lock" :: after) : after = [] := by
  rw [List.map_append] at is
  have none' : "lock" ∉ ((live.filter fun item => item.role ∉ ["lock", "root", "root_parent"]) ++
      live.filter fun item => item.role ∈ ["root", "root_parent"]).map Description.slot := by
    intro inside
    obtain ⟨item, there, same⟩ := List.mem_map.mp inside
    rcases List.mem_append.mp there with there | there <;>
      · have there := List.mem_filter.mp there
        have role := (pair item there.1).mp same
        simp [role] at there
  have few' : ((live.filter fun item => item.role == "lock").map Description.slot).length ≤ 1 := by
    have all : ∀ slot ∈ (live.filter fun item => item.role == "lock").map Description.slot,
        "lock" = slot := by
      intro slot inside
      obtain ⟨item, there, same⟩ := List.mem_map.mp inside
      have there := List.mem_filter.mp there
      rw [← same]
      exact ((pair item there.1).mpr (by simpa using there.2)).symm
    rw [← List.count_eq_length.mpr all]
    exact Nat.le_trans ((List.filter_sublist.map _).count_le _) few
  generalize (live.filter fun item => item.role == "lock").map Description.slot = locks at is few'
  match locks, is, few' with
  | [], is, _ =>
    rw [List.append_nil] at is
    exact absurd (is ▸ by simp) none'
  | [b], is, _ =>
    rcases List.eq_nil_or_concat after with rfl | ⟨init, y, rfl⟩
    · rfl
    · have same : _ ++ [b] = (before ++ "lock" :: init) ++ [y] := is.trans (by simp)
      exact absurd ((List.append_inj' same rfl).1 ▸ by simp) none'
  | _ :: _ :: _, _, few' => simp at few'

/-- The lock's slot + role in the machine's descriptions, as in the table. -/
theorem lock_pair {m : MachineOf Held} {t : List Open} (table : Table m k t) :
    ∀ item ∈ m.descriptions, item.slot = "lock" ↔ item.role = "lock" := by
  intro item inside
  have : view item ∈ t.map Open.view := table.same ▸ List.mem_map_of_mem inside
  obtain ⟨o, there, same⟩ := List.mem_map.mp this
  simp only [view, Open.view, Prod.mk.injEq] at same
  rw [← same.2.2.1, ← same.2.2.2.1]
  exact table.lone.role there

/-- Where a failed run's teardown ends: its error is still to be told, the disk is as it was. With
`all` nothing is open any more, else the store's lock is held as before (`t0`). -/
structure Cleaned (I : Disk → Prop) (error : RuntimeError) (all : Bool) (t0 : List Open)
    (k0 : Kernel)
    (m : MachineOf Held) (k : Kernel) : Prop where
  program : m.program = [.cleanupEnd]
  primary : m.primaryError = some error
  disk : k.disk = k0.disk
  next : k.next = k0.next
  honest : k.honest = k0.honest
  at' : ∃ t, At I m k t ∧ (all = true → t = []) ∧
    (all = false → ∀ o ∈ t0, o.latched = true → o ∈ t)

theorem cleanup_keeps {t : List Open} {m : MachineOf Held} (at' : At I m k t) (alive : Alive k)
    (error : RuntimeError) (all : Bool) :
    Keeps hash sick ask (Good I) (Cleaned I error all t k) (cleanup m error all) k := by
  obtain ⟨slots, open'⟩ := slots_same at'.table
  let live := m.descriptions.filter fun item => !item.closed &&
    (all || item.slot ∈ ["file", "existing", "shard"])
  let order := (live.filter fun item => item.role ∉ ["lock", "root", "root_parent"]) ++
    (live.filter fun item => item.role ∈ ["root", "root_parent"]) ++
    live.filter fun item => item.role == "lock"
  have perm : order.Perm live := parted live
  have program : (cleanup m error all).program = (order.map Description.slot).map
      (fun slot => .before (.close slot)) ++ [.cleanupEnd] := by
    rw [List.map_map]
    rfl
  have started : At I (cleanup m error all) k t := ⟨at'.whole, at'.holds,
    at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩
  have whole : all = true → order.length = t.length := by
    rintro rfl
    have : live = m.descriptions := List.filter_eq_self.mpr fun item inside => by
      simp [open' item inside]
    rw [perm.length_eq, this, ← List.length_map (f := Description.slot), slots, List.length_map]
  refine shuts_keeps (order.map Description.slot) (fun slot => ?_) ?_ started alive program ?_
  · rw [(perm.map Description.slot).count_eq, ← slots]
    exact (List.filter_sublist.map _).count_le slot
  · rintro before slot after is ⟨o, inside, latched, rfl⟩
    have named := at'.table.lone.slot inside latched
    rw [named] at is
    refine ⟨lock_last (live := live) (fun item member =>
      lock_pair at'.table item (List.mem_filter.mp member).1) ?_ is, ?_⟩
    · refine Nat.le_trans ((List.filter_sublist.map _).count_le _) ?_
      rw [slots]
      exact at'.table.lone.few at'.table.once
    · cases all with
      | true => rw [List.length_map]; exact whole rfl
      | false =>
        have : "lock" ∈ order.map Description.slot := by rw [is]; simp
        obtain ⟨item, member, same⟩ := List.mem_map.mp this
        have := (List.mem_filter.mp ((perm.mem_iff).mp member)).2
        simp [same] at this
  · intro m' k' t' primary' program' disk' next' honest' at'' count stay
    refine .reach ⟨program', primary', disk', next', honest', t', at'', fun every => ?_, ?_⟩
    · have := whole every
      rw [List.length_map] at count
      exact List.eq_nil_of_length_eq_zero (by omega)
    · rintro rfl o own latched
      refine stay o own fun listed => ?_
      obtain ⟨item, member, same⟩ := List.mem_map.mp listed
      have := (List.mem_filter.mp ((perm.mem_iff).mp member)).2
      simp [same, at'.table.lone.slot own latched] at this

/-- A store closed: nothing is open, the disk is as it was. -/
structure Closed (I : Disk → Prop) (k0 : Kernel) (m : MachineOf Held) (k : Kernel) : Prop where
  program : m.program = []
  disk : k.disk = k0.disk
  next : k.next = k0.next
  honest : k.honest = k0.honest
  at' : At I m k []

theorem closing_keeps {t : List Open} {m : MachineOf Held} (at' : At I m k t) (alive : Alive k) :
    Keeps hash sick ask (Good I) (Closed I k) (Fvapi.Store.ModelWriter.closing m) k := by
  obtain ⟨slots, open'⟩ := slots_same at'.table
  let live := m.descriptions.filter fun item => !item.closed
  let order := (live.filter fun item => item.role ∉ ["lock", "root", "root_parent"]) ++
    (live.filter fun item => item.role ∈ ["root", "root_parent"]) ++
    live.filter fun item => item.role == "lock"
  have perm : order.Perm live := parted live
  have whole : live = m.descriptions := List.filter_eq_self.mpr fun item inside => by
    simp [open' item inside]
  have program : (Fvapi.Store.ModelWriter.closing m).program =
      .phase "close.quiescent" :: ((order.map Description.slot).map
        (fun slot => .before (.close slot)) ++ []) := by
    rw [List.map_map, List.append_nil]
    rfl
  have started := (FvapiProof.Store.CrashPublication.start_at at'
    (Fvapi.Store.ModelWriter.closing m).program).1
  refine FvapiProof.Store.CrashJob.phases_keeps (names := ["close.quiescent"]) (by decide) started
    program ?_
  intro m1 _ program1 at1
  have length : order.length = t.length := by
    rw [perm.length_eq, whole, ← List.length_map (f := Description.slot), slots, List.length_map]
  refine shuts_keeps (order.map Description.slot) (fun slot => ?_) ?_ at1 alive program1 ?_
  · rw [(perm.map Description.slot).count_eq, whole, slots]
    exact Nat.le_refl _
  · rintro before slot after is ⟨o, inside, latched, rfl⟩
    have named := at'.table.lone.slot inside latched
    rw [named] at is
    refine ⟨lock_last (live := live) (fun item member =>
      lock_pair at'.table item (List.mem_filter.mp member).1) ?_ is, by
        rw [List.length_map]; exact length⟩
    rw [whole, slots]
    exact at'.table.lone.few at'.table.once
  · intro m' k' t' _ program' disk' next' honest' at'' count _
    rw [List.length_map] at count
    have nothing : t' = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact .reach ⟨program', disk', next', honest', nothing ▸ at''⟩

end Closes

end FvapiProof.Store.CrashClose
