import FvapiProof.Store.CrashImage
import FvapiProof.Store.CrashReach
import FvapiProof.Store.CrashSuspended

open private Fvapi.Store.ModelIO.joined Fvapi.Store.ModelIO.action from Fvapi.Store.ModelIO
open private Fvapi.Store.Held.longest Fvapi.Store.Held.unfit from Fvapi.Store.Held

/-! U4B, B5: the directories that an opening of the store works through + one object fetched through
them (contract `docs/contracts/U4B-native.md` § 4). -/
namespace FvapiProof.Store.CrashShelf

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel content keyComponents)
open FvapiSpec.Store.Formats (Convert.key)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashPath FvapiProof.Store.CrashTemp FvapiProof.Store.CrashObjects
  FvapiProof.Store.CrashImage FvapiProof.Store.CrashReach FvapiProof.Store.CrashSuspended

/-- An open directory of the store by its path. -/
structure Folder (live : FvapiSpec.Store.Image) (t : List Open) (path : String) (o : Open)
    (node : FvapiSpec.Store.Inode) : Prop where
  latest : t.reverse.find? (·.path == own path) = some o
  inode : o.inode = node.id
  kind : node.kind = .directory
  live : live.inode node.id = some node

section Folder

variable {live : FvapiSpec.Store.Image} {t : List Open} {path name slot role : String} {o : Open}
  {node : FvapiSpec.Store.Inode} {I : Disk → Prop} {m : MachineOf Held} {k : Kernel}

theorem Folder.more (folder : Folder live t path o node) {new : Open}
    (other : new.path ≠ own path) :
    Folder live (t ++ [new]) path o node :=
  { folder with latest := by simp [other, folder.latest] }

theorem Folder.below (folder : Folder k.disk.live t path o node) (at' : At I m k t) :
    k.folder o.file = some node := by
  have inside : o ∈ t := List.mem_reverse.mp (List.mem_of_find?_eq_some folder.latest)
  simp [FvapiSpec.StoreNative.Kernel.folder, FvapiSpec.StoreNative.Kernel.node,
    at'.table.held o inside, folder.inode, folder.live, folder.kind]

theorem Folder.place (folder : Folder live t path o node) (table : Table m k t)
    (component : Files.Component name) (other : name ≠ "$root") :
    ∃ d, Held.place m (Fvapi.Store.ModelIO.joined path name) = some (d, name) ∧ d.fd = o.file := by
  obtain ⟨d, place, same⟩ := place_joined table folder.latest component other
  exact ⟨d, place, (Prod.mk.inj (congrArg (fun v => (v.1, v.2.1)) same)).2⟩

theorem Folder.asks_directory (folder : Folder live t path o node) (table : Table m k t)
    (component : Files.Component name) (dollar : '$' ∉ name.toList) :
    Held.request m (.openDirectory (Fvapi.Store.ModelIO.joined path name) slot role) =
      some (.openAt o.file name .directory) := by
  obtain ⟨d, place, file⟩ := folder.place table component
    (by rintro rfl; exact dollar (by decide))
  show (if _ = "$parent" then _ else (Held.place m _).map _) = _
  rw [ite_eq_right (joined_plain dollar component.1).2.2, place, ← file]
  rfl

theorem Folder.asks_read (folder : Folder live t path o node) (table : Table m k t)
    (component : Files.Component name) (dollar : '$' ∉ name.toList) :
    Held.request m (.openRead (Fvapi.Store.ModelIO.joined path name) slot role) =
      some (.openAt o.file name (if role = "lock" then .lock else .read)) := by
  obtain ⟨d, place, file⟩ := folder.place table component
    (by rintro rfl; exact dollar (by decide))
  show (Held.place m _).map _ = _
  rw [place, ← file]
  rfl

end Folder

/-! The three directories below the root. -/

def spaces : List String := ["records", "blobs", "tmp"]

theorem spaces_plain {name : String} (inside : name ∈ spaces) : Files.Component name ∧
    '$' ∉ name.toList ∧ name ≠ "" ∧ own name = name ∧
      Fvapi.Store.ModelIO.joined "" name = name := by
  simp only [spaces, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl <;> decide

theorem spaceName_spaces (space : Space) : spaceName space ∈ spaces := by
  cases space <;> decide

/-- The descriptors of an opening: the root's + those of the directories that it has come to, each
one under its own name. -/
structure Shelf (live : FvapiSpec.Store.Image) (root : FvapiSpec.Store.Inode) (top : Open)
    (t : List Open) : Prop where
  above : Folder live t "" top root
  device : Device t root.device
  known : ∀ name ∈ spaces, t.reverse.find? (·.slot == name) = none ∨ ∃ o node,
    t.reverse.find? (·.slot == name) = some o ∧ Folder live t name o node ∧
      live.binding root.id name = some node.id ∧ node.device = root.device

section Shelf

variable {live : FvapiSpec.Store.Image} {root node : FvapiSpec.Store.Inode} {top o : Open}
  {t : List Open} {name : String}

/-- One more directory. -/
theorem Shelf.more (shelf : Shelf live root top t) (inside : name ∈ spaces) (slot : o.slot = name)
    (path : o.path = name) (inode : o.inode = node.id) (kind : node.kind = .directory)
    (there : live.inode node.id = some node) (named : live.binding root.id name = some node.id)
    (device : node.device = root.device) : Shelf live root top (t ++ [o]) := by
  obtain ⟨_, _, some', plain, _⟩ := spaces_plain inside
  refine ⟨shelf.above.more (by rw [path]; exact some'),
    shelf.device.more (by rw [path]; exact some'), fun other among => ?_⟩
  by_cases same : other = name
  · subst same
    exact .inr ⟨o, node, by simp [slot], ⟨by simp [path, plain], inode, kind, there⟩, named,
      device⟩
  · have plainOther := (spaces_plain among).2.2.2.1
    rcases shelf.known other among with none' | ⟨old, folder, found, is, rest⟩
    · exact .inl (by simp [slot, Ne.symm same, none'])
    · exact .inr ⟨old, folder, by simp [slot, Ne.symm same, found],
        is.more (by rw [path, plainOther]; exact Ne.symm same), rest⟩

/-- A descriptor that is no directory of the store. -/
theorem Shelf.beside (shelf : Shelf live root top t) (slot : o.slot ∉ spaces)
    (path : o.path ∉ "" :: spaces) : Shelf live root top (t ++ [o]) := by
  have some' : o.path ≠ "" := fun is => path (is ▸ List.mem_cons_self)
  refine ⟨shelf.above.more some', shelf.device.more some', fun other among => ?_⟩
  have different : o.slot ≠ other := fun is => slot (is ▸ among)
  rcases shelf.known other among with none' | ⟨old, folder, found, is, rest⟩
  · exact .inl (by simp [different, none'])
  · exact .inr ⟨old, folder, by simp [different, found], is.more (fun same => path (by
      rw [same, (spaces_plain among).2.2.2.1]; exact List.mem_cons_of_mem _ among)), rest⟩

/-- A directory below the root, there to be opened. -/
def Roomy (live : FvapiSpec.Store.Image) (root : FvapiSpec.Store.Inode) (name : String) : Prop :=
  ∃ node, live.binding root.id name = some node.id ∧ live.inode node.id = some node ∧
    node.kind = .directory ∧ node.device = root.device

/-- A furnished store has the three. -/
theorem Shelf.there (shelf : Shelf live root top t)
    (whole : FvapiSpec.StoreNative.furnished live root.id = true) (inside : name ∈ spaces) :
    Roomy live root name :=
  let ⟨node, found, kind⟩ := (CrashImage.furnished_inv whole).1 name inside
  let ⟨named, there, device⟩ := CrashImage.below_inv shelf.above.live found
  ⟨node, named, there, kind, device⟩

/-- What the machine knows of a directory. -/
theorem Shelf.told {m : MachineOf Held} {k : Kernel} (table : Table m k t) (name : String) :
    (description m name).isOk = (t.reverse.find? (·.slot == name)).isSome := by
  cases found : t.reverse.find? (·.slot == name) with
  | some o =>
    obtain ⟨d, is, _⟩ := table.slot found
    rw [is]; rfl
  | none =>
    have none' := find_same (f := CrashTable.view) (g := Open.view)
      (xs := m.descriptions.reverse) (ys := t.reverse)
      (p := fun item => item.slot == name && !item.closed) (q := (·.slot == name))
      (by rw [List.map_reverse, List.map_reverse, table.same]) (by
        intro d _ o _ same
        simp only [CrashTable.view, Open.view, Prod.mk.injEq] at same
        simp [same.2.2.1, same.2.2.2.2.2])
    rw [found] at none'
    have is : m.descriptions.reverse.find? (fun item => item.slot == name && !item.closed) = none :=
      Option.map_eq_none_iff.mp none'
    unfold description
    rw [is]; rfl

end Shelf

/-! One object. -/

theorem onside_device {t : List Open} {o : Open} {device other : Nat}
    (onside : Onside (t ++ [o]) o.path other) (some' : o.path ≠ "") (up : o.path ≠ "$parent")
    (is : Device t device) : other = device := by
  rcases onside with root | above | onside
  · exact absurd root some'
  · exact absurd above up
  · exact onside.same (is.more some')

/-- What an object's file says, by the directories on the way to it. -/
theorem content_object {live : FvapiSpec.Store.Image}
    {root above shard file : FvapiSpec.Store.Inode} {key : ObjectKey}
    (rootLive : live.inode root.id = some root) (rootKind : root.kind = .directory)
    (aboveNamed : live.binding root.id (spaceName key.space) = some above.id)
    (aboveLive : live.inode above.id = some above) (aboveKind : above.kind = .directory)
    (aboveDevice : above.device = root.device)
    (shardNamed : live.binding above.id (shardName key) = some shard.id)
    (shardLive : live.inode shard.id = some shard) (shardKind : shard.kind = .directory)
    (shardDevice : shard.device = root.device)
    (fileNamed : live.binding shard.id (fileName key) = some file.id)
    (fileLive : live.inode file.id = some file) (regular : file.kind = .regular)
    (fileDevice : file.device = root.device) :
    content live root.id (keyComponents (Convert.key key)) = .bytes file.bytes := by
  unfold content
  rw [components_key,
    resolve_step _ rootLive rootKind aboveNamed aboveLive aboveDevice,
    resolve_step _ aboveLive aboveKind shardNamed shardLive
      (shardDevice.trans aboveDevice.symm),
    resolve_one shardLive shardKind fileNamed fileLive (fileDevice.trans shardDevice.symm)]
  simp only [regular, ↓reduceIte]

/-- The machine of an opening, what it has acquired apart. -/
def bare (m : MachineOf Held) : MachineOf Held := core { m with acquisition := none }

/-- An opening between two of its files. -/
structure Idle (m : MachineOf Held) : Prop where
  free : Free m
  single : m.activeJob = none

section Idle

variable {m m' : MachineOf Held}

theorem bare_core (same : core m' = core m) : bare m' = bare m :=
  congrArg (fun m : MachineOf Held => { m with acquisition := none }) same

theorem Idle.work (idle : Idle m) (same : work m' = work m) : Idle m' :=
  ⟨idle.free.work same, (work_of same MachineOf.activeJob fun _ => rfl).trans idle.single⟩

theorem Idle.plain (idle : Idle m) (same : CrashTurn.plain m' = CrashTurn.plain m) : Idle m' :=
  idle.work (work_plain same)

theorem Idle.read {buffers : List (Nat × Bytes)} (idle : Idle m)
    (same : CrashMoves.work { m' with readBuffers := buffers } = CrashMoves.work m) : Idle m' :=
  ⟨⟨(work_of same MachineOf.primaryError fun _ => rfl).trans idle.free.first,
    (work_of same MachineOf.entropyActive fun _ => rfl).trans idle.free.drawing,
    (work_of same MachineOf.collectingEntropy fun _ => rfl).trans idle.free.single⟩,
    (work_of same MachineOf.activeJob fun _ => rfl).trans idle.single⟩

end Idle

/-- A file's bytes whole, or the stand-in for one that is too long. -/
theorem taken_ways {length size : Nat} {file : List UInt8} {buffer : Bytes}
    (taken : Taken (some length) size file file.length buffer) :
    buffer.data.toList = file ∨ buffer = Fvapi.Store.Held.unfit length ∧ length < size := by
  unfold Taken at taken
  dsimp only at taken
  split at taken
  · next long => exact .inr ⟨taken, long⟩
  · exact .inl (taken.trans (List.take_of_length_le (Nat.le_refl _)))

theorem unfit_size (length : Nat) : (Fvapi.Store.Held.unfit length).size ≠ length := by
  unfold Fvapi.Store.Held.unfit
  split
  · next none => rw [none]; decide
  · next some' => exact fun is => some' is.symm

/-- What the calls below an open store rest on: its lock, its directory, no name that leads back. -/
structure Footing (I : Disk → Prop) (t : List Open) (root : FvapiSpec.Store.Inode) : Prop where
  guard : Guard I t root.device
  inner : ∀ p, I p → root.id ≠ p.parent
  tree : ∀ p, I p → CrashStore.Tree p

theorem Footing.more {I : Disk → Prop} {t t' : List Open} {root : FvapiSpec.Store.Inode}
    (footing : Footing I t root) (sub : ∀ o ∈ t, o ∈ t') : Footing I t' root :=
  ⟨footing.guard.more sub, footing.inner, footing.tree⟩

/-- More is open than before: directories of the store's, by their names. -/
structure Grown (live : FvapiSpec.Store.Image) (root : Nat) (t t' : List Open) : Prop where
  old : ∀ o ∈ t, o ∈ t'
  new : ∀ o ∈ t', o ∈ t ∨ ∃ name ∈ spaces, live.binding root name = some o.inode

section Grown

variable {live : FvapiSpec.Store.Image} {root parent : Nat} {t t' t'' : List Open} {o : Open}

theorem Grown.none : Grown live root t t := ⟨fun _ h => h, fun _ h => .inl h⟩

theorem Grown.trans (one : Grown live root t t') (two : Grown live root t' t'') :
    Grown live root t t'' :=
  ⟨fun o h => two.old o (one.old o h), fun o h => (two.new o h).elim (one.new o) .inr⟩

theorem Grown.one {name : String} (inside : name ∈ spaces)
    (named : live.binding root name = some o.inode) : Grown live root t (t ++ [o]) := by
  refine ⟨fun _ => List.mem_append_left _, fun other there => ?_⟩
  rcases List.mem_append.mp there with old | new
  · exact .inl old
  · rw [List.mem_singleton.mp new]
    exact .inr ⟨name, inside, named⟩

/-- What a run that has the store in hand holds open: the lock, + at most the trusted parent, the
root, the lock's file + the directories below. -/
structure Crew (live : FvapiSpec.Store.Image) (parent root : Nat) (t : List Open) : Prop where
  lock : ∃ o ∈ t, o.latched = true ∧ live.binding root "LOCK" = some o.inode
  all : ∀ o ∈ t, o.inode = parent ∨ o.inode = root ∨
    ∃ name ∈ "LOCK" :: spaces, live.binding root name = some o.inode

theorem Crew.grown (crew : Crew live parent root t) (grown : Grown live root t t') :
    Crew live parent root t' := by
  obtain ⟨o, inside, flag, named⟩ := crew.lock
  refine ⟨⟨o, grown.old o inside, flag, named⟩, fun other there => ?_⟩
  rcases grown.new other there with old | ⟨name, inside, named⟩
  · exact crew.all other old
  · exact .inr (.inr ⟨name, List.mem_cons_of_mem _ inside, named⟩)

end Grown

section Fetch

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  [Quiet ask] {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {k : Kernel}

/-- One object's file read through its shard, from an open space on. -/
theorem object_keeps (closed : Kept I) {root above : FvapiSpec.Store.Inode} {top o : Open}
    {key : ObjectKey} {role : String} {a : Acquisition} {length : Nat}
    (shelf : Shelf k.disk.live root top t) (named : Named key)
    (folder : Folder k.disk.live t (spaceName key.space) o above)
    (binding : k.disk.live.binding root.id (spaceName key.space) = some above.id)
    (device : above.device = root.device) (footing : Footing I t root) (plain' : role ≠ "lock")
    {m : MachineOf Held} (at' : At I m k t) (idle : Idle m) (is : m.acquisition = some a)
    (long : Fvapi.Store.Held.longest m "selected" = some length)
    (new : a.index.contains key = false)
    (there : sick ∨ ∃ bytes, content k.disk.live root.id (keyComponents (Convert.key key)) =
      .bytes bytes)
    (head : m.program = .before (.openDirectory (Fvapi.Store.ModelIO.joined
        (spaceName key.space) (shardName key)) "read_shard" role) ::
      .before (.stat "read_shard" .directory) ::
      .before (.openRead (objectPath key) "selected" "object_final") ::
      .before (.stat "selected" .regular) :: .before (.read "selected") :: .captureObject key ::
      .before (.close "selected") :: .before (.close "read_shard") :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (buffer : Bytes)
      (file : FvapiSpec.Store.Inode), k'.disk = k.disk → k'.honest = k.honest →
      content k.disk.live root.id (keyComponents (Convert.key key)) = .bytes file.bytes →
      (buffer.data.toList = file.bytes ∨ buffer.size ≠ length ∧ length < file.bytes.length) →
      bare m' = bare m → Idle m' →
      m'.acquisition = some { a with index := a.index.insert key (.bytes buffer) } →
      m'.program = rest → At I m' k' t → Keeps hash sick ask (Good I) done m' k') :
    Keeps hash sick ask (Good I) done m k := by
  have shardC : Files.Component (shardName key) := hex_component named.shard (by decide)
  have shardD : '$' ∉ (shardName key).toList := hex_free named.shard (by decide)
  have fileC : Files.Component (fileName key) := hex_component named.file (by decide)
  have fileD : '$' ∉ (fileName key).toList := hex_free named.file (by decide)
  obtain ⟨parent, isParent⟩ : ∃ parent, parent =
      Fvapi.Store.ModelIO.joined (spaceName key.space) (shardName key) := ⟨_, rfl⟩
  obtain ⟨some1, root1, up1⟩ := joined_plain (parent := spaceName key.space) shardD shardC.1
  have asks1 := folder.asks_directory (slot := "read_shard") (role := role) at'.table shardC shardD
  rw [← isParent] at some1 root1 up1 asks1 head
  have own1 : own parent = parent := ite_eq_right root1
  have apart : ∀ {directory id : Nat} {name : String},
      k.disk.live.binding directory name = some id → id ≠ k.disk.parent :=
    fun is same => (footing.tree _ at'.holds).apart _ _ (is.trans (congrArg some same))
  refine reach_keeps closed (.inl rfl) (folder.below at') (component_iff.mpr shardC)
    (mode := .directory) (.plain (by decide) plain')
    (.inl (footing.guard.inner at' (folder.below at') (apart binding) device))
    (by
      rcases there with ill | ⟨bytes, says⟩
      · exact .inl ill
      · obtain ⟨sh, _,
          ⟨named, live, kind, near⟩, _⟩ := CrashImage.object_inv binding folder.live says
        exact .inr ⟨sh, named, live, kind, by rw [kind]; decide, by rw [kind]; rfl,
          fun id file facts told => .inr (.inr (by
            rw [told, near, device]; exact shelf.device.more (by rw [own1]; exact some1)))⟩)
    at' head idle.free.first asks1 ?_
  intro m1 id1 file1 sh facts1 named1 live1 kind1 device1 _ onside1 work1 program1 at1
  have shDevice : sh.device = root.device := device1.symm.trans
    (onside_device onside1 (by rw [own1]; exact some1) (by rw [own1]; exact up1) shelf.device)
  have folder1 : Folder k.disk.live (t ++ [⟨id1, file1, "read_shard", role, own parent, sh.id, 0,
      some facts1, false⟩]) parent ⟨id1, file1, "read_shard", role, own parent, sh.id, 0,
      some facts1, false⟩ sh := ⟨by simp, rfl, kind1, live1⟩
  obtain ⟨some2, root2, up2⟩ := joined_plain (parent := parent) fileD fileC.1
  have asks2 := folder1.asks_read (slot := "selected") (role := "object_final") at1.table fileC
    fileD
  have path : objectPath key = Fvapi.Store.ModelIO.joined parent (fileName key) := by
    rw [isParent]; exact objectPath_joined key
  rw [← path] at some2 root2 up2 asks2
  rw [ite_eq_right (show "object_final" ≠ "lock" by decide)] at asks2
  have own2 : own (objectPath key) = objectPath key := ite_eq_right root2
  have idle1 := idle.work work1
  have below1 := Folder.below (k := { k with held := k.held ++ [⟨file1, sh.id, 0⟩] }) folder1 at1
  refine reach_keeps closed (.inr rfl) below1 (component_iff.mpr fileC)
    (.plain (by decide) (by decide)) (mode := .read)
    ⟨(footing.guard.one _).inner at1 below1 (apart named1) shDevice,
      (footing.guard.one _).guarded at1, CrashPath.hex_lasting named.file⟩
    (by
      rcases there with ill | ⟨bytes, says⟩
      · exact .inl ill
      · obtain ⟨other, file, ⟨named, live, _, _⟩, filed, fileLive, kind, near, _⟩ :=
          CrashImage.object_inv binding folder.live says
        have same : other.id = sh.id := Option.some.inj (named.symm.trans named1)
        rw [same, live1] at live
        cases live
        exact .inr ⟨file, filed, fileLive, kind, by rw [kind]; decide, by rw [kind]; rfl,
          fun id name facts told => .inr (.inr (by
            rw [told, near, shDevice]
            exact (shelf.device.more (by rw [own1]; exact some1)).more
              (by rw [own2]; exact some2)))⟩)
    at1 program1 idle1.free.first asks2 ?_
  intro m2 id2 file2 file facts2 named2 live2 kind2 device2 size2 onside2 work2 program2
    at2
  have fileDevice : file.device = root.device := device2.symm.trans
    (onside_device onside2 (by rw [own2]; exact some2) (by rw [own2]; exact up2)
      (shelf.device.more (by show own parent ≠ ""; rw [own1]; exact some1)))
  have idle2 := idle1.work work2
  have work12 := work2.trans work1
  have long2 : Fvapi.Store.Held.longest m2 "selected" = some length :=
    (work_of work12 (fun m => Fvapi.Store.Held.longest m "selected") fun _ => rfl).trans long
  refine load_keeps closed (footing.guard.one _) fileDevice kind2 (size2 kind2)
    (at2.node (List.mem_append_right _ List.mem_cons_self) live2) at2 idle2.single
    (Nat.zero_le _) (fun _ => ?_) program2 idle2.free.first ?_
  · rw [List.take_zero, work_of work2 MachineOf.readBuffers fun _ => rfl]
    rw [fresh_buffer (o := ⟨id2, file2, "selected", "object_final", own (objectPath key), file.id,
      0, some facts2, false⟩) at1.table]
    · rfl
    · intro other inside same
      have once := at2.table.once
      rw [List.map_append] at once
      exact (List.nodup_append.mp once).2.2 _ (List.mem_map_of_mem inside) _
        (List.mem_map_of_mem List.mem_cons_self) same
  intro m3 k3 position buffer work3 program3 disk3 honest3 _ there3 all3 at3 has3 taken
  have is3 : m3.acquisition = some a :=
    (work_of (work3.trans work12) MachineOf.acquisition fun _ => rfl).trans is
  have table3 := at3.table.keeps (m' := { m3 with
    program := .before (.close "selected") :: .before (.close "read_shard") :: rest })
    rfl rfl rfl rfl at3.table.buffers rfl rfl
  refine inner_keeps program3 (fun _ _ _ _ h => by cases h) ⟨_, at3⟩ (fun _ e broke =>
    all3.elim (fun h => h) fun all => by
      rw [object_runs (hash := hash) table3 rfl rfl all has3 is3 new] at broke
      cases broke) fun m4 ran => ?_
  obtain ⟨full, _, ran'⟩ := object_ran (hash := hash) table3 rfl rfl has3 is3 ran
  have idle3 := idle2.read work3
  have idle4 : Idle m4 := by rw [ran']; exact ⟨⟨idle3.free.first, idle3.free.drawing,
    idle3.free.single⟩, idle3.single⟩
  have bare4 : bare m4 = bare m := by
    rw [ran']
    exact (bare_core (core_work work3)).trans (bare_core (core_work work12))
  have at4 : At I m4 k3 _ := ⟨at3.whole, at3.holds, by
    rw [ran']; exact at3.table.keeps rfl rfl rfl rfl at3.table.buffers rfl rfl⟩
  refine close_keeps rfl rfl (by rw [there3]; rfl) at4 (by rw [ran']) idle4.free.first ?_
  intro m5 work5 program5 at5
  have idle5 := idle4.read work5
  refine close_keeps rfl rfl ?_ at5 program5 idle5.free.first ?_
  · have live3 : k3.disk.live.inode sh.id = some sh := by rw [disk3]; exact live1
    rw [at5.node (List.mem_append_right _ List.mem_cons_self) live3]
    rfl
  intro m6 work6 program6 at6
  have size3 : facts2.size = file.bytes.length := size2 kind2
  have position3 : facts2.size = position := full
  rw [long2, ← position3, size3] at taken
  refine next m6 _ buffer file disk3 honest3
    (content_object shelf.above.live shelf.above.kind binding folder.live folder.kind device
      named1 live1 kind1 shDevice named2 live2 kind2 fileDevice)
    ((taken_ways taken).imp_right fun ⟨is, long⟩ => ⟨by rw [is]; exact unfit_size length, long⟩)
    ((bare_core (core_work work6)).trans ((bare_core (core_work work5)).trans bare4))
    (idle5.read work6) ?_ program6 at6
  rw [show m6.acquisition = m5.acquisition from
      work_of work6 MachineOf.acquisition fun _ => rfl,
    show m5.acquisition = m4.acquisition from work_of work5 MachineOf.acquisition fun _ => rfl,
    ran']

end Fetch

end FvapiProof.Store.CrashShelf
