import FvapiProof.Store.CrashPublish

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.wholeRead from Fvapi.Store.ModelIO
open private Fvapi.Store.Held.opened Fvapi.Store.Held.buffered Fvapi.Store.Held.longest
  Fvapi.Store.Held.unfit Fvapi.Store.Held.told Fvapi.Store.Held.entry Fvapi.Store.Held.facts
  Fvapi.Store.Held.size from Fvapi.Store.Held

/-! U4B, B5: what an opening of the store does with one name (contract
`docs/contracts/U4B-native.md` § 4): the trusted parent + a name below it opened + told apart, the
lock taken, a file read to its end + kept. -/
namespace FvapiProof.Store.CrashReach

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Proper Latch after advanced)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashRead FvapiProof.Store.CrashPublish

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Quiet ask]
    {I : Disk → Prop}
  {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {k : Kernel}

/-- A name in an open directory opened + told apart. -/
theorem reach_keeps {c : ModelIO.Call} {path slot role name : String} {folder : Nat}
    {mode : Files.OpenMode} {kind : Fvapi.Store.NodeKind} {parent : FvapiSpec.Store.Inode}
    (closed : Kept I) (which : c = .openDirectory path slot role ∨ c = .openRead path slot role)
    (below : k.folder folder = some parent) (component : FvapiSpec.StoreNative.Component name)
    (apart : Apart t slot role) {m : MachineOf Held}
    (proper : Proper m.persistence.root.name k (.openAt folder name (modeOf mode)))
    (there : sick ∨ ∃ node, k.disk.live.binding parent.id name = some node.id ∧
      k.disk.live.inode node.id = some node ∧ node.kind = specKind kind ∧ node.kind ≠ .symlink ∧
      FvapiSpec.StoreNative.opens (modeOf mode) node.kind = true ∧
      ∀ (id file : Nat) (facts : Files.Facts), facts.device = node.device →
        Onside (t ++ [⟨id, file, slot, role, own path, node.id, 0, some facts, false⟩]) (own path)
          facts.device)
    (at' : At I m k t) (head : m.program = .before c :: .before (.stat slot kind) :: rest)
    (first : m.primaryError = none) (asks : Held.request m c = some (.openAt folder name mode))
    (next : ∀ (m' : MachineOf Held) (id file : Nat) (node : FvapiSpec.Store.Inode)
      (facts : Files.Facts), k.disk.live.binding parent.id name = some node.id →
      k.disk.live.inode node.id = some node → node.kind = specKind kind →
      facts.device = node.device → (node.kind = .regular → facts.size = node.bytes.length) →
      Onside (t ++ [⟨id, file, slot, role, own path, node.id, 0, some facts, false⟩]) (own path)
        facts.device →
      work m' = work m → m'.program = rest →
      At I m' { k with held := k.held ++ [⟨file, node.id, 0⟩] }
        (t ++ [⟨id, file, slot, role, own path, node.id, 0, some facts, false⟩]) →
      Keeps hash sick ask (Good I) done m' { k with held := k.held ++ [⟨file, node.id, 0⟩] }) :
    Keeps hash sick ask (Good I) done m k := by
  refine open_keeps closed which below component apart proper
    (there.imp_right fun ⟨node, named, live, _, link, opens, _⟩ => ⟨node, named, live, link, opens⟩)
    at' head first asks ?_
  intro m1 id file node binding live _ work1 program1 at1
  have fits : sick ∨ node.kind = specKind kind ∧ ∀ facts : Files.Facts,
      facts.device = node.device → Onside (t ++ [⟨id, file, slot, role, own path, node.id, 0,
        some facts, false⟩]) (own path) facts.device := by
    rcases there with sick' | ⟨node', named, live', kind, _, _, onside⟩
    · exact .inl sick'
    · rw [binding] at named
      rw [← Option.some.inj named, live] at live'
      cases live'
      exact .inr ⟨kind, onside id file⟩
  refine stat_keeps closed rfl (at1.node (List.mem_append_right _ List.mem_cons_self) live)
    fits at1 program1 ((work_of work1 MachineOf.primaryError fun _ => rfl).trans first) ?_
  intro m2 facts kind device size onside work2 program2 at2
  exact next m2 id file node facts binding live kind device size
    onside (work2.trans work1) program2 at2

/-- The trusted parent, opened by its path. -/
theorem parent_keeps {node : FvapiSpec.Store.Inode} (closed : Kept I)
    (live : k.disk.live.inode k.disk.parent = some node) (empty : k.held = [])
    (fits : sick ∨ node.kind = .directory) {m : MachineOf Held} (at' : At I m k t)
    (head : m.program = .before (.openDirectory "$parent" "parent" "root_parent") ::
      .before (.stat "parent" .directory) :: rest) (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held) (id file : Nat) (facts : Files.Facts),
      node.kind = .directory → work m' = work m → m'.program = rest →
      At I m' { k with held := k.held ++ [⟨file, node.id, 0⟩] }
        (t ++ [⟨id, file, "parent", "root_parent", "$parent", node.id, 0, some facts, false⟩]) →
      Keeps hash sick ask (Good I) done m' { k with held := k.held ++ [⟨file, node.id, 0⟩] }) :
    Keeps hash sick ask (Good I) done m k := by
  have same := (NativeKernel.inode_some live).2
  refine steady_keeps (libc := .openParent m.persistence.root.parent) closed rfl
    (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h) trivial trivial (Quiet.quiet rfl) ?_ m empty
    at' head first ?_ ?_
  · intro k' inside
    exact List.mem_singleton.mp inside
  · show (if "$parent" = "$parent" then _ else _) = _
    rw [ite_eq_left rfl]
  · intro m1 after' reply k' value id count role' same1 program1 inside _ well took
    obtain ⟨file, rfl, opened'⟩ : ∃ file, reply = .opened file ∧
        Fvapi.Store.Held.opened m1 "$parent" "parent" "root_parent" file =
          some (after', value) := by
      cases reply with
      | opened file =>
        refine ⟨file, rfl, ?_⟩
        obtain ⟨x, is, same⟩ := Option.map_eq_some_iff.mp took
        cases same; exact is
      | errno code => exact absurd rfl (well code)
      | _ => cases took
    obtain ⟨free, rfl⟩ : k.descriptor file = none ∧
        k' = { k with held := k.held ++ [⟨file, node.id, 0⟩] } := by
      simp only [replyOf, callOf, after, FvapiSpec.StoreNative.opened] at inside
      split at inside
      · cases inside
      · next free => exact ⟨by simpa using free, same ▸ List.mem_singleton.mp inside⟩
    have settled := settle_straight (hash := hash) (c := .openDirectory "$parent" "parent"
      "root_parent") (id := id) (count := count) (role := role') (before := m1) (m := after')
      (value := value) trivial
    have table := (same_table same1 at'.table).opens (.plain (by decide) (by decide)) free opened'
      (k' := { k with held := k.held ++ [⟨file, node.id, 0⟩] }) rfl rfl
    have now : At I after' { k with held := k.held ++ [⟨file, node.id, 0⟩] }
        (t ++ [⟨m1.nextDescription, file, "parent", "root_parent", "$parent", node.id, 0, none,
          false⟩]) :=
      ⟨at'.whole, at'.holds, table⟩
    have kept : work after' = work m1 ∧ after'.program = m1.program := by
      unfold Fvapi.Store.Held.opened at opened'
      split at opened'
      · cases opened'
      · cases opened'; exact ⟨rfl, rfl⟩
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    have at2 := now.same (same2.trans settled.1)
    have work2 : work m2 = work m := (work_plain (same2.trans settled.1)).trans
      (kept.1.trans (work_plain same1))
    refine stat_keeps closed rfl (at2.node (List.mem_append_right _ List.mem_cons_self)
      (same ▸ live)) (fits.imp_right fun is => ⟨is, fun _ _ => .inr (.inl rfl)⟩) at2
      (program2.trans (kept.2.trans program1))
      ((work_of work2 MachineOf.primaryError fun _ => rfl).trans first) ?_
    intro m3 facts kind _ _ _ work3 program3 at3
    exact next m3 _ file facts kind (work3.trans work2) program3 at3

/-- The store's lock, taken through the latest descriptor. -/
theorem lock_keeps {s : List Open} {o : Open} {node : FvapiSpec.Store.Inode} (closed : Kept I)
    (named : o.slot = "lock") (there : k.node o.file = some node) (regular : node.kind = .regular)
    (latch : Latch k o.file) (free : k.locked = none) {m : MachineOf Held}
    (at' : At I m k (s ++ [o]))
    (head : m.program = .before .lock :: rest) (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held), work m' = work m → m'.program = rest →
      At I m' { k with locked := some o.file } (s ++ [{ o with latched := true }]) →
      Keeps hash sick ask (Good I) done m' { k with locked := some o.file }) :
    Keeps hash sick ask (Good I) done m k := by
  obtain ⟨d, found, seen⟩ := at'.table.slot (slot := "lock") (o := o) (by simp [named])
  have inside' : o ∈ s ++ [o] := List.mem_append_right _ List.mem_cons_self
  refine steady_keeps (libc := .lock o.file) closed rfl (fun _ _ h => by cases h)
    (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) trivial ?_ (Quiet.quiet rfl) ?_ m latch at' head first ?_ ?_
  · refine ⟨?_, .inl free⟩
    show k.kind o.file = _
    unfold Kernel.kind
    rw [there, Option.map_some, regular]
  · intro k' inside
    exact List.mem_singleton.mp inside
  · show ((description m "lock").toOption.map fun found => Files.Call.lock found.fd) = _
    rw [found]
    exact congrArg (fun fd => some (Files.Call.lock fd)) (by
      simp only [view, Open.view, Prod.mk.injEq] at seen
      exact seen.2.1)
  · intro m1 after' reply k' value id count role same program inside _ well took
    have at1 := at'.same same
    obtain ⟨d1, found1, seen1⟩ := at1.table.slot (slot := "lock") (o := o) (by simp [named])
    obtain ⟨rfl, rfl⟩ : reply = .done ∧ after' = { m1 with locked := some o.id } := by
      cases reply with
      | done =>
        obtain ⟨d', is, same'⟩ := Option.map_eq_some_iff.mp took
        have is : (description m1 "lock").toOption = some d' := is
        rw [found1] at is
        cases is
        have known : d1.id = o.id := congrArg Prod.fst seen1
        cases same'
        exact ⟨rfl, by rw [known]⟩
      | errno code => exact absurd rfl (well code)
      | _ => cases took
    obtain rfl : k' = { k with locked := some o.file } := by
      simp only [replyOf, callOf, after, at'.table.held o inside', free, Option.isNone_some,
        Option.any_none, Bool.false_eq_true, or_self, ↓reduceIte] at inside
      exact List.mem_singleton.mp inside
    have settled := settle_straight (hash := hash) (c := .lock) (id := id) (count := count)
      (role := role) (before := m1) (m := { m1 with locked := some o.id }) (value := value) trivial
    have now : At I { m1 with locked := some o.id } { k with locked := some o.file }
        (s ++ [{ o with latched := true }]) :=
      ⟨at'.whole, at'.holds, at1.table.latches named free⟩
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    have same3 := same2.trans settled.1
    exact next m2
      ((work_plain same3).trans (show work m1 = work m from work_plain same))
      (program2.trans program) (now.same same3)

/-! A file read to its end. -/

/-- What is kept of a file of `size` bytes while it is read: all of it so far, or a stand-in where
it is longer than what it is read for. -/
def Taken (length : Option Nat) (size : Nat) (file : List UInt8) (position : Nat)
    (buffer : Fvapi.Store.Bytes) : Prop :=
  match length with
  | some length => if length < size then buffer = Fvapi.Store.Held.unfit length else
      buffer.data.toList = file.take position
  | none => buffer.data.toList = file.take position

theorem joined_list (first second : Fvapi.Store.Bytes) :
    (joined first second).data.toList = first.data.toList ++ second.data.toList := by
  unfold joined
  split
  · next none =>
    have : first.data.toList = [] := List.eq_nil_of_length_eq_zero
      ((FvapiProof.Bytes.size_toList first).trans none)
    rw [this, List.nil_append]
  · simp

section Load

variable {s : List Open} {node : FvapiSpec.Store.Inode} {facts : Files.Facts}
  {id file inode : Nat} {slot role path : String}

/-- The buffer of the latest descriptor before its first read: none. -/
theorem fresh_buffer {m : MachineOf Held} {o : Open} (table : Table m k t)
    (new : ∀ other ∈ t, other.id ≠ o.id) :
    ((m.readBuffers.find? fun item => item.1 == o.id).map Prod.snd).getD .empty = .empty := by
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro buffer inside same
    obtain ⟨other, there, is⟩ := List.mem_map.mp (table.buffers buffer inside)
    exact new other there (is.trans (beq_iff_eq.mp same))

private theorem taken_next {m : MachineOf Held} {found : Description} {position : Nat}
    {bytes : Fvapi.Store.Bytes} (idle : m.activeJob = none)
    (sized : facts.size = node.bytes.length) (short : position ≤ facts.size)
    (known : Fvapi.Store.Held.size m found = facts.size) (at' : found.position = position)
    (named : found.slot = slot)
    (prior : (Fvapi.Store.Held.longest m slot).all (facts.size ≤ ·) = true →
      (((m.readBuffers.find? fun item => item.1 == found.id).map Prod.snd).getD .empty).data.toList
        =
        node.bytes.take position)
    (told : bytes.data.toList = (node.bytes.drop position).take bytes.size) :
    Taken (Fvapi.Store.Held.longest m slot) facts.size node.bytes (position + bytes.size)
      (Fvapi.Store.Held.buffered m found bytes) := by
  have kept : (Fvapi.Store.Held.longest m slot).all (facts.size ≤ ·) = true →
      (if found.position < Fvapi.Store.Held.size m found then
        joined (((m.readBuffers.find? fun item => item.1 == found.id).map Prod.snd).getD .empty)
          bytes
      else ((m.readBuffers.find? fun item => item.1 == found.id).map Prod.snd).getD
        .empty).data.toList =
        node.bytes.take (position + bytes.size) := by
    intro fits
    have prior := prior fits
    rw [known, at']
    split
    · rw [joined_list, prior, told, List.take_add]
    · next full =>
      have all : position = node.bytes.length := by omega
      rw [prior, all, List.take_of_length_le (Nat.le_refl _),
        List.take_of_length_le (Nat.le_add_right _ _)]
  unfold Fvapi.Store.Held.buffered Taken
  simp only [idle, named]
  cases long : Fvapi.Store.Held.longest m slot with
  | none => exact kept (by rw [long]; rfl)
  | some length =>
    dsimp only
    rw [known]
    split
    · rfl
    · next fits =>
      rw [known] at kept
      exact kept (by rw [long]; simpa using fits)

private theorem size_known {m : MachineOf Held} {found : Description} {o : Open}
    (table : Table m k (s ++ [o])) (seen : view found = o.view) (is : o.facts = some facts) :
    Fvapi.Store.Held.size m found = facts.size := by
  have known : found.id = o.id := congrArg Prod.fst seen
  have entry := table.entry o (List.mem_append_right _ List.mem_cons_self)
  unfold Fvapi.Store.Held.size Fvapi.Store.Held.told Fvapi.Store.Held.entry
  rw [known, entry, is]
  rfl

/-- A file read to an end that the kernel told, in however many reads: all of it, unless the storage
is sick. -/
theorem load_keeps {place : Nat} (closed : Kept I) (guard : Guard I s place)
    (onside : node.device = place) (regular : node.kind = .regular)
    (sized : facts.size = node.bytes.length) {m : MachineOf Held} {k : Kernel} {position : Nat}
    (there : k.node file = some node)
    (at' : At I m k (s ++ [⟨id, file, slot, role, path, inode, position, some facts, false⟩]))
    (idle : m.activeJob = none) (short : position ≤ facts.size)
    (prior : (Fvapi.Store.Held.longest m slot).all (facts.size ≤ ·) = true →
      (((m.readBuffers.find? fun item => item.1 == id).map Prod.snd).getD .empty).data.toList =
        node.bytes.take position)
    (head : m.program = .before (.read slot) :: rest) (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (position' : Nat) (buffer : Fvapi.Store.Bytes),
      work { m' with readBuffers := m.readBuffers } = work m → m'.program = rest →
      k'.disk = k.disk → k'.honest = k.honest → k'.locked = k.locked →
      k'.node file = some node → sick ∨ facts.size = position' →
      At I m' k' (s ++ [⟨id, file, slot, role, path, inode, position', some facts, false⟩]) →
      (m'.readBuffers.find? fun item => item.1 == id).map Prod.snd = some buffer →
      Taken (Fvapi.Store.Held.longest m slot) facts.size node.bytes position' buffer →
      Keeps hash sick ask (Good I) done m' k') :
    Keeps hash sick ask (Good I) done m k := by
  obtain ⟨left, few⟩ : ∃ left, facts.size - position ≤ left := ⟨_, Nat.le_refl _⟩
  induction left using Nat.strongRecOn generalizing m k position with
  | _ left ih =>
  refine read_keeps closed guard onside rfl there regular at' head first ?_
  intro m1 found bytes seen told ended work1 buffers1 program1 at1
  have same := fun {α : Type} (f : MachineOf Held → α) (reads : ∀ m, f (work m) = f m) =>
    work_of (m := m) (m' := { m1 with readBuffers := m.readBuffers }) work1 f reads
  have idle1 : m1.activeJob = none := (same MachineOf.activeJob fun _ => rfl).trans idle
  have first1 : m1.primaryError = none := (same MachineOf.primaryError fun _ => rfl).trans first
  have long1 : Fvapi.Store.Held.longest m1 slot = Fvapi.Store.Held.longest m slot :=
    same (fun x => Fvapi.Store.Held.longest x slot) fun _ => rfl
  have there1 : (advanced k file bytes.size).node file = some node := by
    have held := at1.table.held _ (List.mem_append_right _ List.mem_cons_self)
    have before := at'.table.held _ (List.mem_append_right _ List.mem_cons_self)
    unfold Kernel.node at there ⊢
    rw [before] at there
    rw [held]
    exact there
  have known : found.id = id := congrArg Prod.fst seen
  have placed : found.position = position ∧ found.slot = slot := by
    simp only [view, Open.view, Prod.mk.injEq] at seen
    exact ⟨seen.2.2.2.2.1, seen.2.2.1⟩
  have latest : (m1.readBuffers.find? fun item => item.1 == id) =
      some (id, Fvapi.Store.Held.buffered m found bytes) := by
    rw [buffers1, List.find?_append, List.find?_eq_none.mpr]
    · simp
    · intro item inside
      have := (List.mem_filter.mp inside).2
      simpa using this
  have taken := taken_next (facts := facts) (node := node) (slot := slot) idle sized short
    (size_known at'.table seen rfl) placed.1 placed.2 (by rw [known]; exact prior) told
  have short1 : position + bytes.size ≤ facts.size := by
    have told : bytes.data.toList = (node.bytes.drop position).take bytes.size := told
    have fewer := congrArg List.length told
    have whole : bytes.data.toList.length = bytes.size := FvapiProof.Bytes.size_toList bytes
    rw [List.length_take, List.length_drop] at fewer
    omega
  split at program1
  · next some' =>
    refine ih (facts.size - (position + bytes.size)) (by omega) there1 at1 idle1 short1 ?_ program1
      first1 ?_ (Nat.le_refl _)
    · intro fits
      rw [long1] at fits
      rw [latest]
      unfold Taken at taken
      cases long : Fvapi.Store.Held.longest m slot with
      | none => rw [long] at taken; exact taken
      | some length =>
        rw [long] at taken fits
        have fits : facts.size ≤ length := by simpa using fits
        dsimp only at taken
        rw [ite_eq_right (Nat.not_lt_of_le fits)] at taken
        exact taken
    · intro m2 k2 position2 buffer work2 program2 disk2 honest2 locked2 there2 all2 at2 has
        taken2
      rw [long1] at taken2
      exact next m2 k2 position2 buffer (by
        have := congrArg (fun x : MachineOf Held => work { x with
          readBuffers := m.readBuffers }) work2
        exact Eq.trans this work1) program2 disk2 honest2 locked2 there2 all2 at2 has taken2
  · next none =>
    have ended : sick ∨ facts.size = position + bytes.size := ended.imp_right fun ends => by
      have ends : node.bytes.length ≤ position := ends (by omega)
      omega
    exact next m1 _ _ _ work1 program1 rfl rfl rfl there1 ended at1 (by rw [latest]; rfl) taken

private theorem whole_known {m : MachineOf Held} {found : Description} {o : Open}
    (table : Table m k (s ++ [o])) (seen : view found = o.view) (is : o.facts = some facts) :
    @Fvapi.Store.ModelIO.wholeRead Held (Held.world hash) m found =
      (facts.size == o.position) := by
  have known : found.id = o.id := congrArg Prod.fst seen
  have placed : found.position = o.position := by
    simp only [view, Open.view, Prod.mk.injEq] at seen
    exact seen.2.2.2.2.1
  have entry := table.entry o (List.mem_append_right _ List.mem_cons_self)
  unfold Fvapi.Store.ModelIO.wholeRead
  show (Fvapi.Store.Held.facts m found).any _ = _
  unfold Fvapi.Store.Held.facts Fvapi.Store.Held.entry
  rw [known, entry, is, placed]
  rfl

variable {m m' : MachineOf Held} {o : Open} {a : Acquisition} {buffer : Fvapi.Store.Bytes}

/-- CURRENT's bytes taken for the opening. -/
theorem current_ran (table : Table m k (s ++ [o])) (named : o.slot = "current")
    (told : o.facts = some facts)
    (has : (m.readBuffers.find? fun item => item.1 == o.id).map Prod.snd = some buffer)
    (is : m.acquisition = some a)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m .captureCurrent = .ok m') :
    facts.size = o.position ∧
      m' = { m with acquisition := some { a with current := buffer } } := by
  obtain ⟨d, found, seen⟩ := table.slot (slot := "current") (o := o) (by simp [named])
  rw [← show d.id = o.id from congrArg Prod.fst seen] at has
  unfold Fvapi.Store.ModelIO.action at ran
  dsimp only [bind, Except.bind, pure, Except.pure] at ran
  rw [found] at ran
  dsimp only at ran
  rw [has, is] at ran
  dsimp only at ran
  rw [whole_known (hash := hash) table seen told] at ran
  split at ran
  · cases ran
  · next all => exact ⟨by simpa using all, (Except.ok.inj ran).symm⟩

/-- They are, once the file is read to its end. -/
theorem current_runs (table : Table m k (s ++ [o])) (named : o.slot = "current")
    (told : o.facts = some facts) (all : facts.size = o.position)
    (has : (m.readBuffers.find? fun item => item.1 == o.id).map Prod.snd = some buffer)
    (is : m.acquisition = some a) :
    @Fvapi.Store.ModelIO.action Held (Held.world hash) m .captureCurrent =
      .ok { m with acquisition := some { a with current := buffer } } := by
  obtain ⟨d, found, seen⟩ := table.slot (slot := "current") (o := o) (by simp [named])
  rw [← show d.id = o.id from congrArg Prod.fst seen] at has
  unfold Fvapi.Store.ModelIO.action
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [found]
  dsimp only
  rw [has, is]
  dsimp only
  rw [whole_known (hash := hash) table seen told, all]
  simp

/-- An object's bytes taken for the opening. -/
theorem object_ran {key : ObjectKey} (table : Table m k (s ++ [o])) (named : o.slot = "selected")
    (told : o.facts = some facts)
    (has : (m.readBuffers.find? fun item => item.1 == o.id).map Prod.snd = some buffer)
    (is : m.acquisition = some a)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m (.captureObject key) = .ok m') :
    facts.size = o.position ∧ a.index.contains key = false ∧ m' = { m with
      acquisition := some { a with index := a.index.insert key (.bytes buffer) } } := by
  obtain ⟨d, found, seen⟩ := table.slot (slot := "selected") (o := o) (by simp [named])
  rw [← show d.id = o.id from congrArg Prod.fst seen] at has
  unfold Fvapi.Store.ModelIO.action at ran
  dsimp only [bind, Except.bind, pure, Except.pure] at ran
  rw [found] at ran
  dsimp only at ran
  rw [has, is] at ran
  dsimp only at ran
  rw [whole_known (hash := hash) table seen told] at ran
  split at ran
  · cases ran
  · next free =>
    split at ran
    · cases ran
    · next all => exact ⟨by simpa using all, by simpa using free, (Except.ok.inj ran).symm⟩

/-- They are, once the file is read to its end, + but once. -/
theorem object_runs {key : ObjectKey} (table : Table m k (s ++ [o])) (named : o.slot = "selected")
    (told : o.facts = some facts) (all : facts.size = o.position)
    (has : (m.readBuffers.find? fun item => item.1 == o.id).map Prod.snd = some buffer)
    (is : m.acquisition = some a) (new : a.index.contains key = false) :
    @Fvapi.Store.ModelIO.action Held (Held.world hash) m (.captureObject key) = .ok { m with
      acquisition := some { a with index := a.index.insert key (.bytes buffer) } } := by
  obtain ⟨d, found, seen⟩ := table.slot (slot := "selected") (o := o) (by simp [named])
  rw [← show d.id = o.id from congrArg Prod.fst seen] at has
  unfold Fvapi.Store.ModelIO.action
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [found]
  dsimp only
  rw [has, is]
  dsimp only
  rw [whole_known (hash := hash) table seen told, all, new]
  simp

end Load

end FvapiProof.Store.CrashReach
