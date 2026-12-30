import FvapiProof.Store.CrashFound
import FvapiProof.Store.CrashPublication

open private Fvapi.Store.ModelIO.joined from Fvapi.Store.ModelIO
open private Fvapi.Store.ModelWriter.dependencies Fvapi.Store.ModelWriter.generation
  Fvapi.Store.ModelWriter.current Fvapi.Store.ModelWriter.start Fvapi.Store.ModelWriter.calls
  Fvapi.Store.ModelWriter.namespaceDirectories from Fvapi.Store.ModelWriter

/-! U4B, B5: an init from its first call to its last (contract `docs/contracts/U4B-native.md` § 4,
O2 + O3): whatever a kernel answers, the store's name leads to no CURRENT, or to a store whole. -/
namespace FvapiProof.Store.CrashInit

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel)
open FvapiProof.Store.NativeKernel (Whole)
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable
  FvapiProof.Store.CrashMoves FvapiProof.Store.CrashWrite FvapiProof.Store.CrashPath
  FvapiProof.Store.CrashDisk FvapiProof.Store.CrashTemp FvapiProof.Store.CrashPublish
  FvapiProof.Store.CrashJob FvapiProof.Store.CrashStore FvapiProof.Store.CrashObjects
  FvapiProof.Store.CrashStands FvapiProof.Store.CrashReplace FvapiProof.Store.CrashUnborn
  FvapiProof.Store.CrashReach FvapiProof.Store.CrashShelf FvapiProof.Store.CrashOpening
  FvapiProof.Store.CrashFound FvapiProof.Store.CrashPublication FvapiProof.Store.CrashNames

variable {found : FvapiSpec.Store.Image}

/-- A node by its name in the store's directory, no barrier behind it yet. -/
structure Kin (root : FvapiSpec.Store.Inode) (name : String)
    (node : FvapiSpec.Store.Inode) (p : Disk) : Prop where
  named : p.live.binding root.id name = some node.id
  live : p.live.inode node.id = some node

theorem kept_kin {root node : FvapiSpec.Store.Inode} {name : String} (lasting : ¬ Temporary name) :
    Kept (Kin root name node) := by
  intro k next call answer whole careful inside kin
  exact ⟨kept_binding lasting whole careful inside kin.named,
    (kept_node whole careful inside ⟨.inr ⟨root.id, name, lasting, kin.named⟩, kin.live⟩).2⟩

theorem Kin.synced {root node other : FvapiSpec.Store.Inode} {name : String} {k : Kernel}
    (kin : Kin root name node k.disk) : Kin root name node (synced k other).disk :=
  ⟨by rw [synced_live]; exact kin.named, by rw [synced_live]; exact kin.live⟩

/-- A store without CURRENT, before its directory's barrier. -/
structure Rising (honest : Prop) (s : Site) (p : Disk) : Prop where
  ground : Ground p
  unborn : Unborn s.name p
  founded : Founded s.parent s.name s.root p
  space : ∀ space, Kin s.root (spaceName space) (s.space space) p
  tmp : Kin s.root "tmp" s.tmp p
  lock : Kin s.root "LOCK" s.lock p
  latched : honest → Safe p s.lock
  met : ∀ id, (s.found.inode id).isSome = true → (p.live.inode id).isSome = true

/-- Behind that barrier: what the directory holds stays. -/
structure Filled (honest : Prop) (s : Site) (p : Disk) : Prop where
  rising : Rising honest s p
  safe : honest → Safe p s.root
  space : ∀ space, Seat honest s.root (spaceName space) (s.space space) p
  tmp : Seat honest s.root "tmp" s.tmp p
  lock : Seat honest s.root "LOCK" s.lock p

section Kept

variable {honest : Prop} {s : Site} {p : Disk}

theorem kept_rising (sound : s.Sound) : Kept (Rising honest s) := by
  intro k next call answer whole careful inside rising
  exact ⟨kept_ground whole careful inside rising.ground,
    kept_unborn whole careful inside rising.unborn,
    kept_founded sound.root whole careful inside rising.founded,
    fun space => kept_kin (space_lasting space) whole careful inside (rising.space space),
    kept_kin (plain_lasting (by decide)) whole careful inside rising.tmp,
    kept_kin (plain_lasting (by decide)) whole careful inside rising.lock,
    fun h => kept_safe whole careful inside (rising.latched h),
    fun id known => (change_live (after_change inside) (rising.met id known)).1⟩

theorem kept_filled (sound : s.Sound) : Kept (Filled honest s) := by
  intro k next call answer whole careful inside filled
  exact ⟨kept_rising sound whole careful inside filled.rising,
    fun h => kept_safe whole careful inside (filled.safe h),
    fun space => kept_seat (space_lasting space) whole careful inside (filled.space space),
    kept_seat (plain_lasting (by decide)) whole careful inside filled.tmp,
    kept_seat (plain_lasting (by decide)) whole careful inside filled.lock⟩

/-- The directory's barrier. -/
theorem Rising.covered {k : Kernel} (rising : Rising honest s k.disk) (sound : s.Sound)
    (whole : Whole k.disk k.next) (is : honest → k.honest = true)
    (after : Rising honest s (synced k s.root).disk) : Filled honest s (synced k s.root).disk := by
  have name : ∀ {label : String} {node : FvapiSpec.Store.Inode},
    Kin s.root label node k.disk → honest →
      Stays (synced k s.root).disk s.root.id label (· = node.id) := by
    intro label node kin h
    unfold synced
    simp only [is h, ↓reduceIte]
    exact barrier_name sound.root kin.named
  have child : ∀ {label : String} {node : FvapiSpec.Store.Inode}, node.kind = .directory →
      Kin s.root label node k.disk → honest → Safe (synced k s.root).disk node := by
    intro label node kind kin h
    unfold synced
    simp only [is h, ↓reduceIte]
    exact barrier_child whole sound.root kin.named kin.live kind
  exact ⟨after, fun h => synced_safe whole rising.founded.live (is h),
    fun space => ⟨(after.space space).named, (after.space space).live, name (rising.space space),
      child (sound.space space).1 (rising.space space)⟩,
    ⟨after.tmp.named, after.tmp.live, name rising.tmp, child sound.tmp.1 rising.tmp⟩,
    ⟨after.lock.named, after.lock.live, name rising.lock, after.latched⟩⟩

/-- With its own name covered in the parent, the store is there but for its CURRENT. -/
theorem Filled.frame (filled : Filled honest s p)
    (stays : honest → Stays p s.parent s.name (· = s.root.id)) : Frame honest s p where
  tree := filled.rising.ground.tree
  parent := filled.rising.founded.above
  root := filled.rising.founded.own
  named := filled.rising.founded.named
  stays
  live := filled.rising.founded.live
  safe := filled.safe
  space := filled.space
  tmp := filled.tmp
  lock := filled.lock
  met := filled.rising.met

end Kept

theorem spaces_lasting {name : String} (inside : name ∈ spaces) : ¬ Temporary name := by
  simp only [spaces, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl <;> exact plain_lasting (by decide)

/-! What an init finds in the directory that it made: its own names alone. -/

/-- The names in it are the lock's + the directories'; each of these is one of its own + empty. -/
structure Blank (root : FvapiSpec.Store.Inode) (live : FvapiSpec.Store.Image) : Prop where
  own : ∀ label id, live.binding root.id label = some id → label = "LOCK" ∨ label ∈ spaces
  dirs : ∀ name ∈ spaces, ∀ id, live.binding root.id name = some id →
    ∃ node : FvapiSpec.Store.Inode, node.id = id ∧ live.inode id = some node ∧
      node.kind = .directory ∧ node.device = root.device
  empty : ∀ name ∈ spaces, ∀ id, live.binding root.id name = some id →
    ∀ label, live.binding id label = none
  apart : ∀ one ∈ spaces, ∀ two ∈ spaces, ∀ id, live.binding root.id one = some id →
    live.binding root.id two = some id → one = two

section Blank

variable {root : FvapiSpec.Store.Inode} {live old : FvapiSpec.Store.Image}

/-- With the lock's file alone. -/
theorem Blank.first (bare : ∀ label, old.binding root.id label = none)
    (adds : Adds (One root.id "LOCK") old live) : Blank root live := by
  have only : ∀ label id, live.binding root.id label = some id → label = "LOCK" := by
    intro label id is
    by_cases same : label = "LOCK"
    · exact same
    · rw [adds.free (bare label) fun one => same one.2] at is
      cases is
  have never : ∀ name ∈ spaces, ∀ id, live.binding root.id name ≠ some id := by
    intro name inside id is
    rw [only name id is] at inside
    exact absurd inside (by decide)
  exact ⟨fun label id is => .inl (only label id is),
    fun name inside id is => absurd is (never name inside id),
    fun name inside id is => absurd is (never name inside id),
    fun name inside _ _ id is => absurd is (never name inside id)⟩

/-- With one directory more. -/
theorem Blank.made {k : Kernel} {name : String} (blank : Blank root k.disk.live)
    (whole : Whole k.disk k.next) (below : root.id < k.next) (inside : name ∈ spaces) :
    Blank root (FvapiSpec.StoreNative.made k root name .directory).disk.live := by
  have named : ∀ directory label, (FvapiSpec.StoreNative.made k root name
      .directory).disk.live.binding directory label = if directory = root.id ∧ label = name then
        some k.next else k.disk.live.binding directory label := by
    intro directory label
    rw [made_image, binding_replace]
    rfl
  have told : ∀ id, (FvapiSpec.StoreNative.made k root name .directory).disk.live.inode id =
      if id = k.next then some ⟨k.next, root.device, .directory, []⟩ else
        k.disk.live.inode id := by
    intro id
    rw [made_image]
    exact inode_replace _ _ _
  have known : ∀ {directory label id}, k.disk.live.binding directory label = some id →
      id < k.next := by
    intro directory label id is
    obtain ⟨binding, there, rfl⟩ := NativeKernel.binding_some is
    exact whole.names binding there
  refine ⟨fun label id is => ?_, fun label here id is => ?_, fun label here id is other => ?_,
    fun one first two second id is is' => ?_⟩
  · rw [named] at is
    split at is
    · next h => exact .inr (h.2 ▸ inside)
    · exact blank.own label id is
  · rw [named] at is
    split at is
    · cases is
      exact ⟨⟨k.next, root.device, .directory, []⟩, rfl, by rw [told, ite_eq_left rfl], rfl, rfl⟩
    · obtain ⟨node, same, live, kind, device⟩ := blank.dirs label here id is
      exact ⟨node, same, by rw [told, ite_eq_right (Nat.ne_of_lt (known is))]; exact live, kind,
        device⟩
  · rw [named] at is
    split at is
    · cases is
      exact made_empty whole (Nat.ne_of_lt below) other
    · have apart : id ≠ root.id := by
        intro same
        have none' := blank.empty label here id is label
        rw [same] at none'
        rw [none'] at is
        cases is
      rw [named, ite_eq_right fun h => apart h.1]
      exact blank.empty label here id is other
  · rw [named] at is is'
    split at is <;> split at is'
    · next h h' => exact h.2.trans h'.2.symm
    · cases is
      exact absurd (known is') (Nat.lt_irrefl _)
    · cases is'
      exact absurd (known is) (Nat.lt_irrefl _)
    · exact blank.apart one first two second id is is'

theorem Blank.roomy {name : String} (blank : Blank root live) (inside : name ∈ spaces)
    (there : (live.binding root.id name).isSome = true) : Roomy live root name := by
  obtain ⟨id, is⟩ := Option.isSome_iff_exists.mp there
  obtain ⟨node, rfl, known, kind, device⟩ := blank.dirs name inside id is
  exact ⟨node, is, known, kind, device⟩

/-- There is room for every object. -/
theorem Blank.spare {space : Spaces} (blank : Blank root live)
    (named : ∀ which, live.binding root.id (spaceName which) = some (space which).id) :
    Spare space Named live := by
  have empty : ∀ which label, live.binding (space which).id label = none := fun which =>
    blank.empty _ (spaceName_spaces which) _ (named which)
  refine ⟨fun same => ?_, fun key _ inode is => ?_, fun one _ _ _ inode is => ?_,
    fun key digest => ⟨digest, fun inode is => ?_⟩⟩
  · exact absurd (blank.apart _ (spaceName_spaces .record) _ (spaceName_spaces .blob) _
      (named .record) (same ▸ named .blob)) (by decide)
  · rw [empty] at is
    cases is
  · rw [empty] at is
    cases is
  · rw [empty] at is
    cases is

/-- There is none for a CURRENT but its own. -/
theorem Blank.clear (blank : Blank root live) : Swept live root.id ∧
    live.binding root.id "CURRENT" = none := by
  have free : ∀ label, (label = "LOCK" ∨ label ∈ spaces → False) →
      live.binding root.id label = none := by
    intro label other
    cases is : live.binding root.id label with
    | none => rfl
    | some id => exact absurd (blank.own label id is) other
  refine ⟨fun label temporary => free label fun is => ?_, free _ (by decide)⟩
  rcases is with rfl | inside
  · exact plain_lasting (by decide) temporary
  · exact spaces_lasting inside temporary

end Blank

section Steps

variable {hash : Hash} {sick : Prop} {J : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {root : FvapiSpec.Store.Inode} {top : Open}
  {honest : Prop}

/-- The lock: its file made, synced + taken. -/
theorem latched_keeps (closed : Kept J) (under : Under J t "" top root)
    (device : Device t root.device) (own' : ∀ p, J p → p.root = root.id)
      (apart : ∀ o ∈ t, o.slot ≠ "lock")
    {m : MachineOf Held} {k : Kernel} (at' : At J m k t) (first : m.primaryError = none)
    (idle : m.allocating = none) (is : honest → k.honest = true) (unlocked : k.locked = none)
    (bare : sick ∨ ∀ label, k.disk.live.binding root.id label = none)
    (head : m.program = .before (.create "LOCK" "lock" "lock") :: .before (.stat "lock" .regular) ::
      .before (.syncFile "lock") :: .before .lock :: .phase "init.locked" :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (o : Open)
      (lock : FvapiSpec.Store.Inode),
      lock.kind = .regular → lock.device = root.device → o.slot = "lock" → o.path = "LOCK" →
      o.latched = true → o.inode = lock.id → Kin root "LOCK" lock k'.disk →
      (honest → Safe k'.disk lock) → k'.honest = k.honest → sick ∨ Blank root k'.disk.live →
      work m' = work m → m'.program = rest → At J m' k' (t ++ [o]) →
      Keeps hash sick (Mine found) (Good J) done m' k') : Keeps hash sick (Mine found)
        (Good J) done m k := by
  refine latch_keeps closed under own' apart at' unlocked first idle
    (bare.imp_right fun bare => bare _) head ?_
  intro m1 k1 id file inode work1 program1 honest1 locked1 fresh1 names1 at1
  let o : Open := ⟨id, file, "lock", "lock", own "LOCK", inode, 0, none, false⟩
  let lock : FvapiSpec.Store.Inode := ⟨inode, root.device, .regular, []⟩
  have there1 : k1.node file = some lock :=
    at1.node (o := o) (List.mem_append_right _ List.mem_cons_self) fresh1.node
  have first1 := (work_of work1 MachineOf.primaryError fun _ => rfl).trans first
  refine stat_keeps closed (o := o) rfl there1 (.inr ⟨rfl, fun facts told => .inr (.inr (by
    rw [told]; exact device.more (by show own "LOCK" ≠ ""; decide)))⟩) at1 program1 first1 ?_
  intro m2 facts _ _ _ _ work2 program2 at2
  let o2 : Open := { o with facts := some facts }
  have work2 := work2.trans work1
  refine sync_keeps closed (.inl ⟨"lock", rfl⟩) there1 (.inl rfl) (.inr ⟨lock, there1, by
    rw [own' _ at2.holds]; exact fresh1.named⟩) at2 program2
    ((work_of work2 MachineOf.primaryError fun _ => rfl).trans first) (ask_slot (o := o2) at2) ?_
  intro m3 plain3 program3 at3
  have work3 := (work_plain plain3).trans work2
  have live3 : (synced k1 lock).disk.live.inode lock.id = some lock := by
    rw [synced_live]; exact fresh1.node
  have there3 : (synced k1 lock).node file = some lock :=
    at3.node (o := o2) (List.mem_append_right _ List.mem_cons_self) live3
  refine lock_keeps closed (o := o2) rfl there3 rfl ⟨lock, there3, by
    rw [own' _ at3.holds, synced_live]; exact fresh1.named⟩ (locked1.trans unlocked) at3 program3
    ((work_of work3 MachineOf.primaryError fun _ => rfl).trans first) ?_
  intro m4 work4 program4 at4
  refine phases_keeps (names := ["init.locked"]) (by decide) at4 program4 ?_
  intro m5 plain5 program5 at5
  refine next m5 _ { o2 with latched := true } lock rfl rfl rfl
    (show own "LOCK" = "LOCK" by decide) rfl rfl ⟨?_, live3⟩ (fun h => ?_) honest1 ?_
    ((work_plain plain5).trans (work4.trans work3)) program5 at5
  · show (synced k1 lock).disk.live.binding root.id "LOCK" = _
    rw [synced_live]
    exact fresh1.named
  · exact synced_safe at1.whole fresh1.node (honest1.trans (is h))
  · rcases bare, names1 with ⟨ill | bare, ill | names1⟩
    · exact .inl ill
    · exact .inl ill
    · exact .inl ill
    · refine .inr (.first bare ?_)
      show Adds _ _ (synced k1 lock).disk.live
      rw [synced_live]
      exact names1

/-- The store's directories, made. -/
theorem making_keeps (closed : Kept J) (under : Owned found J t "" top root) :
    ∀ (names : List String) {m : MachineOf Held} {k : Kernel},
      (∀ name ∈ names, name ∈ spaces) → At J m k t → m.primaryError = none →
      sick ∨ Blank root k.disk.live →
      m.program = names.map (fun name => .before (.mkdir name name false)) ++ rest →
      (∀ (m' : MachineOf Held) (k' : Kernel), plain m' = plain m → m'.program = rest →
        k'.honest = k.honest → sick ∨ Blank root k'.disk.live ∧ (∀ name, name ∈ names ∨
          (k.disk.live.binding root.id name).isSome = true →
            (k'.disk.live.binding root.id name).isSome = true) →
        At J m' k' t → Keeps hash sick (Mine found) (Good J) done m' k') →
      Keeps hash sick (Mine found) (Good J) done m k
  | [], m, k, _, at', _, blank, head, next => next m k rfl head rfl (blank.imp_right fun blank =>
      ⟨blank, fun _ was => was.elim (fun h => nomatch h) fun h => h⟩) at'
  | name :: names, m, k, inside, at', first, blank, head, next => by
    have here := inside name List.mem_cons_self
    obtain ⟨component, dollar, _, _, path⟩ := spaces_plain here
    have other : name ≠ "$root" := by rintro rfl; exact dollar (by decide)
    have current : name ≠ "CURRENT" := by rintro rfl; exact absurd here (by decide)
    obtain ⟨d, place, file, _⟩ := under.place at' component other
    rw [path] at place
    refine mkdir_keeps closed (under.below at') (under.inner _ at'.holds) under.guard
      (component_iff.mpr component) current (spaces_lasting here) at' head first ?_ ?_
    · show (Held.place m name).map _ = _
      rw [place, ← file]
      rfl
    intro m1 k1 plain1 program1 honest1 _ names1 at1
    have step : sick ∨ Blank root k1.disk.live ∧ ∀ other, other = name ∨
        (k.disk.live.binding root.id other).isSome = true →
          (k1.disk.live.binding root.id other).isSome = true := by
      rcases blank with ill | blank
      · exact .inl ill
      rcases names1 with ill | ⟨bound, rfl⟩ | ⟨free, rfl⟩
      · exact .inl ill
      · exact .inr ⟨blank, fun other was => was.elim (fun is => is ▸ bound) fun h => h⟩
      · have below : root.id < k.next :=
          at'.whole.inodes _ (NativeKernel.inode_some (under.live _ at'.holds)).1
        refine .inr ⟨blank.made at'.whole below here, fun other was => ?_⟩
        by_cases same : other = name
        · rw [same, made_new.1]
          rfl
        · rw [made_image, binding_replace, ite_eq_right fun h => same h.2]
          exact was.resolve_left same
    refine making_keeps closed under names (fun name inner => inside name
      (List.mem_cons_of_mem _ inner)) at1
      ((same_of plain1 MachineOf.primaryError fun _ => rfl).trans first)
      (step.imp_right And.left) program1 ?_
    intro m2 k2 plain2 program2 honest2 names2 at2
    refine next m2 k2 (plain2.trans plain1) program2 (honest2.trans honest1) ?_ at2
    rcases step, names2 with ⟨ill | ⟨_, one⟩, ill | ⟨blank2, all⟩⟩
    · exact .inl ill
    · exact .inl ill
    · exact .inl ill
    · refine .inr ⟨blank2, fun other was => ?_⟩
      rcases was with inner | was
      · rcases List.mem_cons.mp inner with rfl | inner
        · exact all _ (.inr (one _ (.inl rfl)))
        · exact all _ (.inl inner)
      · exact all _ (.inr (one _ (.inr was)))

/-- They are made, opened + told apart. -/
theorem furnish_keeps (closed : Kept J) (under : Owned found J t "" top root)
    (tree : ∀ p, J p → Tree p) (device : Device t root.device)
    (closed' : ∀ name ∈ spaces, t.reverse.find? (·.slot == name) = none)
    {m : MachineOf Held} {k : Kernel} (at' : At J m k t) (first : m.primaryError = none)
    (blank : sick ∨ Blank root k.disk.live)
    (head : m.program = spaces.map (fun name => .before (.mkdir name name false)) ++
      (spaces.flatMap entered ++ rest))
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (t' : List Open),
      k'.honest = k.honest → Shelf k'.disk.live root top t' →
      Grown k'.disk.live root.id t t' →
      (∀ name ∈ spaces, (t'.reverse.find? (·.slot == name)).isSome) →
      (∀ path, path ∉ spaces →
        t'.reverse.find? (·.path == path) = t.reverse.find? (·.path == path)) →
      sick ∨ Blank root k'.disk.live → work m' = work m → m'.program = rest → At J m' k' t' →
      Keeps hash sick (Mine found) (Good J) done m' k') :
    Keeps hash sick (Mine found) (Good J) done m k := by
  refine making_keeps closed under spaces (fun _ inside => inside) at' first blank head ?_
  intro m1 k1 plain1 program1 honest1 blank1 at1
  have shelf1 : Shelf k1.disk.live root top t :=
    ⟨⟨under.latest, under.inode, under.kind, under.live _ at1.holds⟩, device,
      fun name inside => .inl (closed' name inside)⟩
  refine spaces_keeps closed spaces (fun _ inside => inside) ⟨under.guard, under.inner, tree⟩ shelf1
    (blank1.imp_right fun ⟨blank1, all⟩ name inside => blank1.roomy inside (all _ (.inl inside)))
    at1 ((same_of plain1 MachineOf.primaryError fun _ => rfl).trans first) program1 ?_
  intro m2 k2 t2 disk2 honest2 shelf2 grown2 has beside work2 program2 at2
  exact next m2 k2 t2 (honest2.trans honest1)
    (by rw [disk2]; exact shelf2) (by rw [disk2]; exact grown2)
    (fun name inside => has name (.inl inside)) beside
    (by rw [disk2]; exact blank1.imp_right And.left)
    (work2.trans (work_plain plain1)) program2 at2

end Steps

/-! What an opening or an init has opened is what a publication works through. -/

section Desk

variable {live : FvapiSpec.Store.Image} {root : FvapiSpec.Store.Inode} {top : Open}
  {t : List Open}

theorem _root_.FvapiProof.Store.CrashShelf.Shelf.taken (shelf : Shelf live root top t)
    (all : ∀ name ∈ spaces, (t.reverse.find? (·.slot == name)).isSome) {name : String}
    (inside : name ∈ spaces) : ∃ o node, Folder live t name o node ∧
      live.binding root.id name = some node.id ∧ node.device = root.device := by
  rcases shelf.known name inside with none' | ⟨o, node, _, folder, named, device⟩
  · have := all name inside
    rw [none'] at this
    cases this
  · exact ⟨o, node, folder, named, device⟩

theorem _root_.FvapiProof.Store.CrashShelf.Shelf.desk {parent : Nat} (shelf : Shelf live root top t)
    (crew : Crew live parent root.id t)
    (all : ∀ name ∈ spaces, (t.reverse.find? (·.slot == name)).isSome) :
    ∃ (space : Spaces) (tmp : FvapiSpec.Store.Inode) (tops : Space → Open),
      (∀ which, (space which).kind = .directory ∧ (space which).device = root.device ∧
        live.binding root.id (spaceName which) = some (space which).id ∧
        live.inode (space which).id = some (space which)) ∧
      (tmp.kind = .directory ∧ tmp.device = root.device ∧
        live.binding root.id "tmp" = some tmp.id ∧ live.inode tmp.id = some tmp) ∧
      ∀ s : Site, s.parent = parent → s.root = root → s.space = space → s.tmp = tmp →
        live.binding root.id "LOCK" = some s.lock.id → Desk t s top tops := by
  obtain ⟨o, node, folder, named, device⟩ := shelf.taken all (name := "records") (by decide)
  obtain ⟨o', node', folder', named', device'⟩ := shelf.taken all (name := "blobs") (by decide)
  obtain ⟨o'', node'', folder'', named'', device''⟩ := shelf.taken all (name := "tmp") (by decide)
  refine ⟨fun | .record => node | .blob => node', node'', fun | .record => o | .blob => o',
    fun which => ?_, ⟨folder''.kind, device'', named'', folder''.live⟩,
    fun s above is is' is'' latch => ?_⟩
  · cases which with
    | record => exact ⟨folder.kind, device, named, folder.live⟩
    | blob => exact ⟨folder'.kind, device', named', folder'.live⟩
  · refine ⟨⟨shelf.above.latest, by rw [is]; exact shelf.above.inode⟩, fun which => ?_,
      by rw [is]; exact shelf.device, ?_, fun other inside => ?_⟩
    · cases which with
      | record => exact ⟨folder.latest, by rw [is']; exact folder.inode⟩
      | blob => exact ⟨folder'.latest, by rw [is']; exact folder'.inode⟩
    · obtain ⟨other, inside, flag, bound⟩ := crew.lock
      exact ⟨other, inside, flag, Option.some.inj (bound.symm.trans latch)⟩
    · rcases crew.all other inside with here | here | ⟨name, one, bound⟩
      · exact .inl (here.trans above.symm)
      · exact .inr (.inl (here.trans (by rw [is])))
      · simp only [spaces, List.mem_cons, List.not_mem_nil, or_false] at one
        rcases one with rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inl (Option.some.inj (bound.symm.trans latch))))
        · refine .inr (.inr (.inr (.inr ⟨.record, ?_⟩)))
          rw [is']
          exact Option.some.inj (bound.symm.trans named)
        · refine .inr (.inr (.inr (.inr ⟨.blob, ?_⟩)))
          rw [is']
          exact Option.some.inj (bound.symm.trans named')
        · refine .inr (.inr (.inr (.inl ?_)))
          rw [is'']
          exact Option.some.inj (bound.symm.trans named'')

end Desk

/-- What a list of objects brings. -/
def Brought (items : List CacheEntry) (key : ObjectKey) (bytes : Fvapi.Store.Bytes) : Prop :=
  ∃ item ∈ items, item.key = key ∧ item.bytes = bytes

section Fill

variable {hash : Hash} {sick : Prop} {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {honest : Prop} {s : Site} {root beside : Open}
  {top : Space → Open} {mode : NamespaceMode} {items : List CacheEntry} {m : MachineOf Held}
  {k : Kernel}

theorem Rising.stead {p : Disk} (rising : Rising honest s p) : Stead s p :=
  ⟨rising.ground.tree.live, rising.founded.above, rising.founded.own, rising.founded.live,
    fun space => (rising.space space).live, rising.tmp.live, rising.lock.live, rising.lock.named,
    rising.met⟩

/-- The first objects, then the barriers of all that is there: the root's, its parent's. -/
theorem depended_keeps (sound : s.Sound) (desk : Desk t s root top)
    (parent : t.reverse.find? (·.path == own "$parent") = some beside ∧ beside.inode = s.parent)
    (one : ∀ p, Rising honest s p → I p) (named : ∀ item ∈ items, Named item.key)
    {keys : ObjectKey → Prop} (at' : At (Rising honest s) m k t) (free : Free m)
    (is : honest → k.honest = true) (fits : sick ∨ Fits s.space keys items m k)
    (head : m.program = jobs "object_temp" mode [] items ++
      (.before (.syncDirectory "records" "records") :: .before (.syncDirectory "blobs" "blobs") ::
        .before (.syncDirectory "$root" "root") ::
          .before (.syncDirectory "$parent" "root_parent") :: rest))
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), core m' = core m → Free m' →
      m'.program = rest → k'.honest = k.honest →
      sick ∨ Left s.space keys items k.disk.live k'.disk.live →
      At (Ready honest s.name s (Brought items)) m' k' t →
      Keeps hash sick (Mine s.found) (Good I) done m' k') :
    Keeps hash sick (Mine s.found) (Good I) done m k := by
  have closed : Kept (Rising honest s) := kept_rising sound
  have device : ∀ space, Device t (s.space space).device := fun space => by
    rw [(sound.space space).2]
    exact desk.device
  have under : ∀ space, Owned s.found (Rising honest s) t (spaceName space) (top space)
    (s.space space) :=
    fun space =>
      { latest := (desk.space space).1
        inode := (desk.space space).2
        kind := (sound.space space).1
        live := fun p holds => (holds.space space).live
        inner := fun p holds is =>
          holds.ground.tree.apart _ _ ((holds.space space).named.trans (congrArg some is))
        guard := by
          rw [(sound.space space).2]
          exact desk.guard fun _ holds => holds.stead
        there := desk.there fun _ holds => holds.stead
        met := fun _ holds => holds.met }
  let H : Disk → Prop := fun p => ∀ item ∈ items, Holds honest s.space item.key item.bytes p
  have closedH : Kept H := by
    intro k next call answer whole careful inside holds item member
    exact kept_holds (named item member) whole careful inside (holds item member)
  refine stronger (J := Rising honest s) (reached := fun m' k' => core m' = core m ∧ Free m' ∧
    k'.honest = k.honest ∧ (sick ∨ Left s.space keys items k.disk.live k'.disk.live) ∧
    At (fun p => Rising honest s p ∧ H p) m' k' t ∧ m'.program =
      .before (.syncDirectory "$root" "root") :: .before (.syncDirectory "$parent" "root_parent") ::
        rest) one ?_ ?_
  · refine objects_keeps closed under device (fun _ holds => holds.ground.tree) (by decide)
      (by decide) named at' free is fits head ?_
    intro m1 k1 core1 free1 program1 honest1 left1 at1 holds1
    exact .reach ⟨core1, free1, honest1, left1, ⟨at1.whole, ⟨at1.holds, holds1⟩, at1.table⟩,
      program1⟩
  rintro m1 k1 ⟨core1, free1, honest1, left1, at1, program1⟩
  have is1 : honest → k1.honest = true := fun h => honest1.trans (is h)
  have there1 : k1.node root.file = some s.root :=
    at1.node (List.mem_reverse.mp (List.mem_of_find?_eq_some desk.root.1))
      (by rw [desk.root.2]; exact at1.holds.1.founded.live)
  refine stronger (J := fun p => Rising honest s p ∧ H p) (reached := fun m' k' =>
    plain m' = plain m1 ∧ k'.honest = k1.honest ∧ k'.disk.live = k1.disk.live ∧
      At (fun p => Filled honest s p ∧ H p) m' k' t ∧ m'.program = .before
        (.syncDirectory "$parent" "root_parent") :: rest)
    (fun p holds => one p holds.1) ?_ ?_
  · refine sync_keeps (kept_and closed closedH) (.inr ⟨_, _, rfl⟩) there1 (.inr sound.root)
      (.inl ((desk.guard fun _ holds => holds.1.stead).guarded at1)) at1 program1 free1.first
        (ask_root at1 desk.root.1) ?_
    intro m2 plain2 program2 at2
    exact .reach ⟨plain2, rfl, synced_live _ _,
      ⟨at2.whole, ⟨at1.holds.1.covered sound at1.whole is1 at2.holds.1,
      at2.holds.2⟩, at2.table⟩, program2⟩
  rintro m2 k2 ⟨plain2, honest2, same2, at2, program2⟩
  obtain ⟨node, id, kind, _, _⟩ := at2.holds.1.rising.ground.above
  have live2 : k2.disk.live.inode node.id = some node := by assumption
  have above2 := at2.holds.1.rising.founded.above
  have there2 : k2.node beside.file = some node :=
    at2.node (List.mem_reverse.mp (List.mem_of_find?_eq_some parent.1))
      (by rw [parent.2, ← above2, ← id]; exact live2)
  refine stronger (J := fun p => Filled honest s p ∧ H p) (reached := fun m' k' =>
    plain m' = plain m2 ∧ k'.honest = k2.honest ∧ k'.disk.live = k2.disk.live ∧
      At (Ready honest s.name s (Brought items)) m' k' t ∧ m'.program = rest)
    (fun p holds => one p holds.1.rising) ?_ ?_
  · refine sync_keeps (kept_and (kept_filled sound) closedH) (.inr ⟨_, _, rfl⟩) there2 (.inr kind)
      (.inl ((desk.guard fun _ holds => holds.1.rising.stead).guarded at2)) at2 program2
        (free1.plain plain2).first (asks_barrier at2.table parent.1) ?_
    intro m3 plain3 program3 at3
    have filled := at3.holds.1
    refine .reach ⟨plain3, rfl, synced_live _ _,
      ⟨at3.whole, ⟨filled.rising.ground, filled.rising.unborn,
      filled.frame fun h => ?_, filled.rising.founded.bare, ?_⟩, at3.table⟩, program3⟩
    · unfold synced
      simp only [honest2.trans (is1 h), ↓reduceIte]
      rw [← above2, ← id]
      exact barrier_name kind (by rw [id, above2]; exact at2.holds.1.rising.founded.named)
    · rintro key bytes ⟨item, member, rfl, rfl⟩
      exact at3.holds.2 item member
  rintro m3 k3 ⟨plain3, honest3, same3, at3, program3⟩
  have plain3 := plain3.trans plain2
  exact next m3 k3 ((core_plain plain3).trans core1) (free1.plain plain3) program3
    (honest3.trans (honest2.trans honest1)) (by rw [same3, same2]; exact left1) at3

variable {generation : RecordRef .generation} {number : Nat} {bytes record : Fvapi.Store.Bytes}
  {key : ObjectKey} {objects : ObjectKey → Fvapi.Store.Bytes → Prop}

/-- The generation's record, then CURRENT for the first time. -/
theorem begun_keeps (sound : s.Sound)
    (digests : ∀ key bytes, objects key bytes → Named key) (desk : Desk t s root top)
    (parent : t.reverse.find? (·.path == own "$parent") = some beside ∧ beside.inode = s.parent)
    (one : ∀ p, Ground p → Unborn s.name p → I p)
    (young : ∀ inode p, Ground p → Young honest s ⟨inode, bytes.data.toList, objects⟩ p → I p)
    (new : ∀ inode p, Ground p → Stands honest s [⟨inode, bytes.data.toList, objects⟩] p → I p)
    (named : ∀ item ∈ items, Named item.key) (keyNamed : Named key) (record' : key.space = .record)
    (covers : Covers [] items key record objects)
    {keys : ObjectKey → Prop} (at' : At (Ready honest s.name s (Brought items)) m k t)
    (free : Free m) (is : honest → k.honest = true)
    (fits : sick ∨ m.persistence.taped = false ∧ Spare s.space keys k.disk.live ∧ keys key ∧
      Swept k.disk.live s.root.id ∧ k.disk.live.binding s.root.id "CURRENT" = none)
    (head : m.program = .phase "init.dependencies_durable" ::
      (jobs "generation_temp" mode ["generation.published"] [⟨key, record, .black⟩] ++
        (.before (.syncDirectory "records" "records") :: .phase "generation.durable" ::
          .file ⟨"CURRENT", bytes, "current_temp", mode, .current generation number true⟩ :: rest)))
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (inode : Nat),
      core m' = core (installed m) → Free m' → m'.program = rest → k'.honest = k.honest →
      At (fun p => Ground p ∧ Stands honest s [⟨inode, bytes.data.toList, objects⟩] p) m' k' t →
      Keeps hash sick (Mine s.found) (Good I) done m' k') :
    Keeps hash sick (Mine s.found) (Good fun p => Ground p ∧ Unborn s.name p)
      (Nears (hash := hash) (sick := sick) (ask := Mine s.found)
        (Good fun p => Ground p ∧ Unborn s.name p) (Keeps hash sick (Mine s.found) (Good I) done))
      m k := by
  have digests' : ∀ key bytes, Brought items key bytes → Named key := by
    rintro key bytes ⟨item, member, rfl, _⟩
    exact named item member
  have closed : Kept (Ready honest s.name s (Brought items)) := kept_ready sound digests'
  have device : ∀ space, Device t (s.space space).device := fun space => by
    rw [(sound.space space).2]
    exact desk.device
  have under := desk.spaces (J := Ready honest s.name s (Brought items)) sound
    fun _ holds => holds.frame
  have keyNamed' : ∀ item ∈ [(⟨key, record, .black⟩ : CacheEntry)], Named item.key := by
    intro item inside
    rw [List.mem_singleton.mp inside]
    exact keyNamed
  refine stronger (J := Ready honest s.name s (Brought items)) (reached := fun m' k' =>
    core m' = core m ∧ Free m' ∧ k'.honest = k.honest ∧
      (sick ∨ Swept k'.disk.live s.root.id ∧
        k'.disk.live.binding s.root.id "CURRENT" = none) ∧
      At (Ready honest s.name s objects) m' k' t ∧ m'.program = .file
        ⟨"CURRENT", bytes, "current_temp", mode,
        .current generation number true⟩ :: rest) (fun _ holds => ⟨holds.ground, holds.unborn⟩)
    ?_ ?_
  · refine phases_keeps (names := ["init.dependencies_durable"]) (by decide) at' head ?_
    intro m1 plain1 program1 at1
    refine jobs_keeps device (by decide) (by decide) _ closed (keys := keys) under
      (fun _ holds => holds.frame.tree) keyNamed' at1 (free.plain plain1) is
      (fits.imp_right fun ⟨untaped, spare, wanted, _⟩ =>
        ⟨(same_of plain1 (fun m => m.persistence.taped) fun _ => rfl).trans untaped, spare,
          fun item inside => by rw [List.mem_singleton.mp inside]; exact wanted, by simp⟩)
      program1 ?_
    intro m2 k2 core2 free2 program2 honest2 left2 at2 put2
    refine barrier_keeps (space := .record) closed (under .record) at2 free2
      (fun h => honest2.trans (is h)) program2 (fun item inside _ => put2 item inside) ?_
    intro m3 k3 plain3 program3 honest3 live3 at3 holds3
    refine phases_keeps (names := ["generation.durable"]) (by decide) at3 program3 ?_
    intro m4 plain4 program4 at4
    have same := plain4.trans plain3
    refine .reach ⟨(core_plain same).trans (core2.trans (core_plain plain1)), free2.plain same,
      honest3.trans honest2, ?_, ⟨at4.whole, ⟨at4.holds.ground, at4.holds.unborn, at4.holds.frame,
        at4.holds.bare, fun wanted bytes' known => ?_⟩, at4.table⟩, program4⟩
    · rw [live3]
      rcases fits, left2 with ⟨ill | ⟨_, _, _, swept, bare⟩, ill | left2⟩
      · exact .inl ill
      · exact .inl ill
      · exact .inl ill
      · exact .inr ⟨fun label temporary => left2.plain.free (swept label temporary)
          fun other => other.1 temporary, left2.plain.free bare fun other => other.2 rfl⟩
    rcases covers wanted bytes' known with ⟨_, picked, _⟩ | brought | ⟨rfl, rfl⟩
    · cases picked
    · exact at4.holds.objects wanted bytes' brought
    · exact holds3 ⟨wanted, bytes', .black⟩ List.mem_cons_self record'
  rintro m5 k5 ⟨core5, free5, honest5, clear5, at5, program5⟩
  refine stronger (J := Ready honest s.name s objects) (fun _ holds => ⟨holds.ground, holds.unborn⟩)
    (first_keeps (I := I) (done := done) sound digests desk parent
      (fun p holds => one p holds.ground holds.unborn) young new at5 free5
      (fits.imp_right fun fits =>
        (congrArg (fun m : MachineOf Held => m.persistence.taped) core5).trans fits.1) clear5
      (fun h => honest5.trans (is h)) program5 ?_)
    fun _ _ near => .reach (near.wider fun _ _ ⟨t, at'⟩ =>
      ⟨t, at'.whole, ⟨at'.holds.ground, at'.holds.unborn⟩, at'.table⟩)
  intro m6 k6 inode core6 free6 program6 honest6 at6
  refine next m6 k6 inode (core6.trans ?_) free6 program6 (honest6.trans honest5) at6
  show { core m5 with installed := true } = { core m with installed := true }
  rw [core5]

end Fill

/-! The program of an init, piece by piece. -/

/-- The lock. -/
def latches (rest : List Instruction) : List Instruction :=
  .before (.create "LOCK" "lock" "lock") :: .before (.stat "lock" .regular) ::
    .before (.syncFile "lock") :: .before .lock :: .phase "init.locked" :: rest

/-- The store's directories. -/
def furnishes (rest : List Instruction) : List Instruction :=
  spaces.map (fun name => .before (.mkdir name name false)) ++ (spaces.flatMap entered ++ rest)

/-- The generation's record + CURRENT. -/
def begins (mode : NamespaceMode) (key : ObjectKey) (record bytes : Fvapi.Store.Bytes)
    (generation : RecordRef .generation) (number : Nat) : List Instruction :=
  .phase "init.dependencies_durable" ::
    (jobs "generation_temp" mode ["generation.published"] [⟨key, record, .black⟩] ++
      (.before (.syncDirectory "records" "records") :: .phase "generation.durable" ::
        [.file ⟨"CURRENT", bytes, "current_temp", mode, .current generation number true⟩]))

/-- The first objects + every barrier before the generation. -/
def fills (mode : NamespaceMode) (items : List CacheEntry) (rest : List Instruction) :
    List Instruction :=
  jobs "object_temp" mode [] items ++
    (.before (.syncDirectory "records" "records") :: .before (.syncDirectory "blobs" "blobs") ::
      .before (.syncDirectory "$root" "root") ::
        .before (.syncDirectory "$parent" "root_parent") :: rest)

/-- What the disk may be while a store is made: no store, or CURRENT under its name + no barrier
behind it yet, or the store whole. -/
inductive Founding (honest : Prop) (name : String) (bytes : Fvapi.Store.Bytes)
    (objects : ObjectKey → Fvapi.Store.Bytes → Prop) (p : Disk) : Prop
  | unborn : Unborn name p → Founding honest name bytes objects p
  | young {s : Site} {inode : Nat} : s.Sound → s.name = name →
      Young honest s ⟨inode, bytes.data.toList, objects⟩ p → Founding honest name bytes objects p
  | stands {s : Site} {inode : Nat} : s.Sound → s.name = name →
      Stands honest s [⟨inode, bytes.data.toList, objects⟩] p → Founding honest name bytes objects p

/-- Where an init ends: the store stands, the directories to work through are open. -/
def Raised (honest : Prop) (name : String) (found : FvapiSpec.Store.Image)
    (bytes : Fvapi.Store.Bytes) (objects : ObjectKey → Fvapi.Store.Bytes → Prop)
    (first : MachineOf Held) (barriers : Bool) (m : MachineOf Held) (k : Kernel) : Prop :=
  ∃ (s : Site) (inode : Nat) (t : List Open) (root : Open) (top : Space → Open), s.Sound ∧
    s.name = name ∧ s.found = found ∧ Desk t s root top ∧
      Ended (fun p => Ground p ∧ Stands honest s [⟨inode, bytes.data.toList, objects⟩] p) first
        barriers t m k

/-- What the process found as it started is still there. -/
def Met (found : FvapiSpec.Store.Image) (p : Disk) : Prop :=
  ∀ id, (found.inode id).isSome = true → (p.live.inode id).isSome = true

theorem kept_met {found : FvapiSpec.Store.Image} : Kept (Met found) :=
  fun _ _ inside met id known => (change_live (after_change inside) (met id known)).1

/-- The store's directory as this process made it. -/
structure Settled (parent : Nat) (name : String) (root : FvapiSpec.Store.Inode)
    (found : FvapiSpec.Store.Image) (p : Disk) : Prop extends Founded parent name root p where
  met : Met found p

section Whole

variable {hash : Hash} {sick : Prop} {honest : Prop} {name : String} {k : Kernel}
  {mode : NamespaceMode} {objects : ObjectKey → Fvapi.Store.Bytes → Prop}

/-- An init begins with the store's directory. -/
theorem init_program {m : MachineOf Held} {root : SealedRoot} {record : Fvapi.Store.Bytes}
    (generation : root.data.observe (objectKey (.record root.reference)) = .bytes record) :
    (Fvapi.Store.ModelWriter.initialization m mode root).program =
      .before (.openDirectory "$parent" "parent" "root_parent") ::
      .before (.stat "parent" .directory) :: .before (.mkdir "$root" "root" true) ::
      .phase "init.root_created" :: .before (.openDirectory "$root" "root" "root") ::
      .before (.stat "root" .directory) ::
        latches (furnishes (fills mode (root.data.cacheFor (root.fresh.filter fun key =>
          key != objectKey (.record root.reference)))
          (begins mode (objectKey (.record root.reference)) record root.current
            ⟨root.reference.digest, root.reference.bytes⟩ root.state.generation))) := by
  simp only [Fvapi.Store.ModelWriter.initialization, Fvapi.Store.ModelWriter.start,
    Fvapi.Store.ModelWriter.namespaceDirectories, Fvapi.Store.ModelWriter.dependencies,
    Fvapi.Store.ModelWriter.generation, generation, Fvapi.Store.ModelWriter.current,
    Fvapi.Store.ModelWriter.calls, latches, furnishes, fills, begins, spaces, entered,
    jobs, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, List.cons_append, List.nil_append, ↓reduceIte]

/-- An init whose store's name is taken: the run ends there, nothing has changed. -/
theorem init_refused {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Quiet ask]
    {J : Disk → Prop} {done : MachineOf Held → Kernel → Prop} (sick' : sick) (closed : Kept J)
    (makes : ∀ {k directory}, FvapiSpec.StoreNative.Beside k directory →
      ask k (.makeDirectory directory name))
    (component : Files.Component name) {m m0 : MachineOf Held}
    (rooted : m0.persistence.root.name = name) (at' : At J m0 k []) (free : Free m0)
    (above : ∃ node, k.disk.live.inode k.disk.parent = some node)
    (taken : (k.disk.live.binding k.disk.parent name).isSome = true)
    {root : SealedRoot} {record : Fvapi.Store.Bytes}
    (generation : root.data.observe (objectKey (.record root.reference)) = .bytes record)
    (head : m0.program = (Fvapi.Store.ModelWriter.initialization m mode root).program) :
    Keeps hash sick ask (Good J) done m0 k := by
  obtain ⟨parent, live⟩ := above
  have parentId := (NativeKernel.inode_some live).2
  have busy : k.disk.live.binding parent.id name = none → False := by
    intro free
    rw [parentId.symm, free] at taken
    cases taken
  exact found_keeps closed live makes rooted component (.inl sick') at' free.first
    (fun _ _ free => (busy free).elim) (head.trans (init_program generation))
      fun free => (busy free).elim

/-- An init from its first instruction to its last: until CURRENT has its name there is no store,
from then on there is none or the new one whole. -/
theorem init_keeps (component : Files.Component name)
    (digests : ∀ key bytes, objects key bytes → Named key) {m m0 : MachineOf Held}
    (rooted : m0.persistence.root.name = name)
    (at' : At (fun p => Ground p ∧ Unborn name p) m0 k []) (free : Free m0)
    (idle : m0.allocating = none) (met : Met found k.disk) (is : honest → k.honest = true)
    {root : SealedRoot} {record : Fvapi.Store.Bytes}
    (generation : root.data.observe (objectKey (.record root.reference)) = .bytes record)
    (keys : ∀ item ∈ root.data.cacheFor (root.fresh.filter fun key =>
      key != objectKey (.record root.reference)), Named item.key)
    (keyNamed : Named (objectKey (.record root.reference)))
    (covers : Covers [] (root.data.cacheFor (root.fresh.filter fun key =>
      key != objectKey (.record root.reference))) (objectKey (.record root.reference)) record
      objects)
    (fits : sick ∨ k.disk.live.binding k.disk.parent name = none ∧
      m0.persistence.taped = false ∧ ((root.data.cacheFor (root.fresh.filter fun key =>
        key != objectKey (.record root.reference))).map CacheEntry.key).Nodup ∧
      ∀ item ∈ root.data.cacheFor (root.fresh.filter fun key =>
        key != objectKey (.record root.reference)), item.key ≠ objectKey (.record root.reference))
    (head : m0.program = (Fvapi.Store.ModelWriter.initialization m mode root).program) :
    Keeps hash sick (Mine found) (Good fun p => Ground p ∧ Unborn name p)
      (Nears (hash := hash) (sick := sick) (ask := Mine found)
        (Good fun p => Ground p ∧ Unborn name p) (Keeps hash sick (Mine found)
          (Good fun p => Ground p ∧ Founding honest name root.current objects p)
          (Raised honest name found root.current objects (installed m0) k.honest))) m0 k := by
  let items := root.data.cacheFor (root.fresh.filter fun key =>
    key != objectKey (.record root.reference))
  let left := latches (furnishes (fills mode items (begins mode (objectKey (.record root.reference))
    record root.current ⟨root.reference.digest, root.reference.bytes⟩ root.state.generation)))
  have program : m0.program =
      .before (.openDirectory "$parent" "parent" "root_parent") ::
      .before (.stat "parent" .directory) :: .before (.mkdir "$root" "root" true) ::
      .phase "init.root_created" :: .before (.openDirectory "$root" "root" "root") ::
      .before (.stat "root" .directory) :: left := head.trans (init_program generation)
  let I : Disk → Prop := fun p => Ground p ∧ Founding honest name root.current objects p
  have wide : ∀ p, Ground p → Unborn name p → I p := fun _ ground unborn => ⟨ground, .unborn unborn⟩
  have closed0 : Kept fun p => Ground p ∧ Unborn name p := kept_and kept_ground kept_unborn
  obtain ⟨parent, parentId, parentKind, parentSafe⟩ := at'.holds.1.above
  -- The store's directory.
  refine stronger (J := fun p => (Ground p ∧ Unborn name p) ∧ Met found p) (reached := fun m' k' =>
    ∃ (o top : Open) (node : FvapiSpec.Store.Inode), node.kind = .directory ∧
      Folder k'.disk.live [o, top] "$parent" o parent ∧ Shelf k'.disk.live node top [o, top] ∧
      (∀ name ∈ spaces, [o, top].reverse.find? (·.slot == name) = none) ∧
      (∀ x ∈ [o, top], x.slot ≠ "lock") ∧
      (∀ label, k'.disk.live.binding node.id label = none) ∧ k'.honest = k.honest ∧
      k'.locked = none ∧ work m' = work m0 ∧
      At (fun p => (Ground p ∧ Unborn name p) ∧ Settled k.disk.parent name node found p) m' k'
        [o, top] ∧
      m'.program = left) (fun _ holds => holds.1) ?_ ?_
  · have closed : Kept fun p => (Ground p ∧ Unborn name p) ∧ Met found p := by
      intro _ _ _ _ whole careful inside holds
      exact ⟨closed0 whole careful inside holds.1, kept_met whole careful inside holds.2⟩
    refine found_keeps closed (by rw [← parentId]; exact parentSafe.live)
      (fun _ => trivial) rooted component
      (fits.imp_right fun fits => ⟨parentKind, by rw [parentId]; exact fits.1⟩)
      ⟨at'.whole, ⟨at'.holds, met⟩, at'.table⟩ free.first
      (fun here there _ => ?_) program ?_
    · refine ⟨⟨at'.holds.1.made at'.whole, at'.holds.2.made at'.whole at'.holds.1 there here⟩,
        fun id known => ?_⟩
      rw [(made_disk _ _ _ _).1]
      show ((FvapiSpec.Store.replaceInode k.disk.live _).inode id).isSome = true
      rw [inode_replace]
      split
      · rfl
      · exact met id known
    intro _ m1 k1 o top node kind bare founded folder shelf free1 plain1 honest1 locked1 work1
      program1 at1
    exact .reach ⟨o, top, node, kind, folder, shelf, free1, plain1, bare, honest1, locked1, work1,
      ⟨at1.whole, ⟨at1.holds.1, { founded with met := at1.holds.2 }⟩, at1.table⟩, program1⟩
  rintro m1 k1 ⟨o, top, node, kind, folder1, shelf1, free1, plain1, bare1, honest1, locked1, work1,
    at1, program1⟩
  have is1 : honest → k1.honest = true := fun h => honest1.trans (is h)
  have closed1 : Kept fun p =>
    (Ground p ∧ Unborn name p) ∧ Settled k.disk.parent name node found p := by
    intro _ _ _ _ whole careful inside holds
    exact ⟨closed0 whole careful inside holds.1,
      { kept_founded kind whole careful inside holds.2.toFounded with
        met := kept_met whole careful inside holds.2.met }⟩
  have apart1 : ∀ p, (Ground p ∧ Unborn name p) ∧ Settled k.disk.parent name node found p →
      node.id ≠ p.parent := fun p holds same =>
    holds.1.1.tree.apart _ _ (holds.2.named.trans (congrArg some same))
  -- The lock.
  refine stronger (J := fun p =>
    (Ground p ∧ Unborn name p) ∧ Settled k.disk.parent name node found p)
    (reached := fun m' k' => ∃ (latch : Open) (lock : FvapiSpec.Store.Inode),
      lock.kind = .regular ∧ lock.device = node.device ∧ latch.slot = "lock" ∧ latch.path = "LOCK" ∧
      latch.latched = true ∧ latch.inode = lock.id ∧ k'.honest = k.honest ∧
      (sick ∨ Blank node k'.disk.live) ∧ work m' = work m0 ∧
      At (fun p => ((Ground p ∧ Unborn name p) ∧ Settled k.disk.parent name node found p) ∧
        Kin node "LOCK" lock p ∧ (honest → Safe p lock)) m' k' ([o, top] ++ [latch]) ∧
      m'.program = furnishes (fills mode items (begins mode (objectKey (.record root.reference))
        record root.current ⟨root.reference.digest, root.reference.bytes⟩ root.state.generation)))
    (fun _ holds => holds.1) ?_ ?_
  · refine latched_keeps closed1 ⟨shelf1.above.latest, shelf1.above.inode, kind,
      fun p holds => holds.2.live, apart1⟩ shelf1.device (fun _ holds => holds.2.own) plain1 at1
      ((work_of work1 MachineOf.primaryError fun _ => rfl).trans free.first)
      ((work_of work1 MachineOf.allocating fun _ => rfl).trans idle) is1 locked1
      (.inr bare1) program1 ?_
    intro m2 k2 latch lock regular device slot path flag inode kin safe honest2 blank2 work2
      program2 at2
    exact .reach ⟨latch, lock, regular, device, slot, path, flag, inode, honest2.trans honest1,
      blank2, work2.trans work1, ⟨at2.whole, ⟨at2.holds, kin, safe⟩, at2.table⟩, program2⟩
  rintro m2 k2 ⟨latch, lock, regular, lockDevice, slot2, path2, flag2, inode2, honest2, blank2,
    work2, at2, program2⟩
  have latch_apart : ∀ name ∈ spaces, (latch.slot == name) = false := by
    intro name inside
    rw [slot2]
    simp only [spaces, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl <;> rfl
  have closed2 : Kept fun p =>
    ((Ground p ∧ Unborn name p) ∧ Settled k.disk.parent name node found p) ∧
      Kin node "LOCK" lock p ∧ (honest → Safe p lock) := by
    intro _ _ _ _ whole careful inside holds
    exact ⟨closed1 whole careful inside holds.1, kept_kin (plain_lasting (by decide)) whole careful
      inside holds.2.1, fun h => kept_safe whole careful inside (holds.2.2 h)⟩
  -- The directories.
  refine stronger (J := fun p =>
    ((Ground p ∧ Unborn name p) ∧ Settled k.disk.parent name node found p) ∧
      Kin node "LOCK" lock p ∧ (honest → Safe p lock))
    (reached := fun m' k' => ∃ t : List Open, Shelf k'.disk.live node top t ∧
      Crew k'.disk.live k.disk.parent node.id t ∧
        (∀ name ∈ spaces, (t.reverse.find? (·.slot == name)).isSome) ∧
      t.reverse.find? (·.path == own "$parent") = some o ∧ k'.honest = k.honest ∧
      (sick ∨ Blank node k'.disk.live) ∧ work m' = work m0 ∧ At (fun p =>
        ((Ground p ∧ Unborn name p) ∧
        Settled k.disk.parent name node found p) ∧ Kin node "LOCK" lock p ∧ (honest → Safe p lock))
          m' k' t ∧
      m'.program = fills mode items (begins mode (objectKey (.record root.reference))
        record root.current ⟨root.reference.digest, root.reference.bytes⟩ root.state.generation))
    (fun _ holds => holds.1.1) ?_ ?_
  · have member : ∀ x ∈ [o, top] ++ [latch], x = o ∨ x = top ∨ x = latch := by
      intro x inside
      simpa using inside
    refine furnish_keeps (root := node) (top := top) closed2
      { latest := ?_
        inode := shelf1.above.inode
        kind
        live := fun p holds => holds.1.2.live
        inner := fun p holds => apart1 p holds.1
        guard := ⟨⟨latch, by simp, flag2, fun p holds => ⟨by
            rw [holds.1.2.own, inode2]; exact holds.2.1.named, lock, by
            rw [inode2]; exact holds.2.1.live⟩⟩, fun p holds => ⟨node, by
            rw [holds.1.2.own]; exact holds.1.2.live, rfl⟩⟩
        met := fun p holds => holds.1.2.met
        there := fun p holds x inside => by
          rcases member x inside with rfl | rfl | rfl
          · obtain ⟨above, live⟩ := holds.1.1.1.tree.live
            rw [folder1.inode, parentId, ← holds.1.2.above, live]
            rfl
          · rw [shelf1.above.inode, holds.1.2.live]
            rfl
          · rw [inode2, holds.2.1.live]
            rfl } (fun _ holds => holds.1.1.1.tree) (shelf1.device.more ?_) ?_
      at2 ((work_of work2 MachineOf.primaryError fun _ => rfl).trans free.first) blank2 program2 ?_
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons,
        show (latch.path == own "") = false by rw [path2]; rfl]
      exact shelf1.above.latest
    · rw [path2]; decide
    · intro name inside
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons,
        latch_apart name inside]
      exact free1 name inside
    intro m3 k3 t3 honest3 shelf3 grown3 all3 beside3 blank3 work3 program3 at3
    have crew : Crew k3.disk.live k.disk.parent node.id ([o, top] ++ [latch]) := by
      refine ⟨⟨latch, by simp, flag2, by rw [inode2]; exact at3.holds.2.1.named⟩,
        fun x inside => ?_⟩
      rcases member x inside with rfl | rfl | rfl
      · exact .inl (folder1.inode.trans parentId)
      · exact .inr (.inl shelf1.above.inode)
      · exact .inr (.inr ⟨"LOCK", List.mem_cons_self, by
          rw [inode2]; exact at3.holds.2.1.named⟩)
    refine .reach ⟨t3, shelf3, crew.grown grown3, all3, (beside3 _ (by decide)).trans ?_,
      honest3.trans honest2, blank3, work3.trans work2, at3, program3⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons,
      show (latch.path == own "$parent") = false by rw [path2]; rfl]
    exact folder1.latest
  rintro m3 k3 ⟨t, shelf3, crew3, all3, beside3, honest3, blank3, work3, at3, program3⟩
  obtain ⟨space, tmp, tops, spaces3, tmp3, desk3⟩ := shelf3.desk crew3 all3
  let s : Site := ⟨k.disk.parent, name, node, space, tmp, lock, found⟩
  have sound : s.Sound := ⟨kind, fun which => ⟨(spaces3 which).1, (spaces3 which).2.1⟩,
    ⟨tmp3.1, tmp3.2.1⟩, regular, lockDevice⟩
  have desk : Desk t s top tops := desk3 s rfl rfl rfl rfl at3.holds.2.1.named
  have beside : t.reverse.find? (·.path == own "$parent") = some o ∧ o.inode = s.parent :=
    ⟨beside3, folder1.inode.trans parentId⟩
  have free3 : Free m3 := free.work work3
  have is3 : honest → k3.honest = true := fun h => honest3.trans (is h)
  -- The first objects, then the generation + CURRENT.
  refine depended_keeps sound desk beside (fun _ holds => ⟨holds.ground, holds.unborn⟩) keys
    (keys := Named) ⟨at3.whole,
      ⟨at3.holds.1.1.1, at3.holds.1.1.2, at3.holds.1.2.toFounded, fun which =>
      ⟨(spaces3 which).2.2.1, (spaces3 which).2.2.2⟩, ⟨tmp3.2.2.1, tmp3.2.2.2⟩, at3.holds.2.1,
      at3.holds.2.2, at3.holds.1.2.met⟩, at3.table⟩ free3 is3 (by
        rcases fits, blank3 with ⟨ill | fits, ill | blank3⟩
        · exact .inl ill
        · exact .inl ill
        · exact .inl ill
        · exact .inr ⟨(work_of work3 (fun m => m.persistence.taped) fun _ => rfl).trans fits.2.1,
            blank3.spare fun which => (spaces3 which).2.2.1, keys, fits.2.2.1⟩) program3 ?_
  intro m4 k4 core4 free4 program4 honest4 left4 at4
  refine begun_keeps (I := I) (rest := []) sound digests desk beside wide
    (fun inode p ground young => ⟨ground, .young sound rfl young⟩)
    (fun inode p ground stands => ⟨ground, .stands sound rfl stands⟩) keys keyNamed rfl covers at4
    free4 (fun h => honest4.trans (is3 h)) (by
      rcases fits, blank3, left4 with ⟨ill | fits, ill | blank3, ill | left4⟩
      · exact .inl ill
      · exact .inl ill
      · exact .inl ill
      · exact .inl ill
      · exact .inl ill
      · exact .inl ill
      · exact .inl ill
      · obtain ⟨swept, bare⟩ := blank3.clear
        exact .inr ⟨(congrArg (fun m : MachineOf Held => m.persistence.taped) core4).trans
          ((work_of work3 (fun m => m.persistence.taped) fun _ => rfl).trans fits.2.1),
          left4.spare, ⟨keyNamed, fits.2.2.2⟩, fun label temporary =>
            left4.plain.free (swept label temporary) fun other => other.1 temporary,
          left4.plain.free bare fun other => other.2 rfl⟩) program4 ?_
  intro m5 k5 inode core5 free5 program5 honest5 at5
  refine .reach ⟨s, inode, t, top, tops, sound, rfl, rfl, desk, program5, core5.trans ?_, free5,
    honest5.trans (honest4.trans honest3), at5⟩
  show { core m4 with installed := true } = _
  rw [core4, core_work work3]
  rfl

end Whole

end FvapiProof.Store.CrashInit
