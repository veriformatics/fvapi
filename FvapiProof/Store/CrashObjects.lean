import FvapiProof.Store.CrashStore
import FvapiProof.Store.Formats.Bounds

open private Fvapi.Store.ModelIO.joined Fvapi.Store.ModelIO.calls from Fvapi.Store.ModelIO

/-! U4B, B5: a list of objects published + covered (contract `docs/contracts/U4B-native.md` § 4,
O2): each one's file job, then the barrier of its space. Afterwards every one of them `Lasts`.
`Spare` = the places of the objects still to come are free: so none of their jobs meets a name that
is taken. -/
namespace FvapiProof.Store.CrashObjects

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel)
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable
  FvapiProof.Store.CrashMoves FvapiProof.Store.CrashPath FvapiProof.Store.CrashDisk
  FvapiProof.Store.CrashNames FvapiProof.Store.CrashTemp FvapiProof.Store.CrashPublish
  FvapiProof.Store.CrashJob FvapiProof.Store.CrashStore

variable {found : FvapiSpec.Store.Image}

/-! Where an object is. -/

def spaceName : Space → String
  | .blob => "blobs"
  | .record => "records"

def shardName (key : ObjectKey) : String := String.ofList (key.digest.hex.toList.take 2)
def fileName (key : ObjectKey) : String := String.ofList (key.digest.hex.toList.drop 2)

theorem objectPath_joined (key : ObjectKey) : objectPath key = Fvapi.Store.ModelIO.joined
    (Fvapi.Store.ModelIO.joined (spaceName key.space) (shardName key)) (fileName key) := by
  have some' : spaceName key.space ≠ "" := by cases key.space <;> decide
  have more : ∀ a b : String, a ≠ "" → a ++ "/" ++ b ≠ "" := by
    intro a b _ h
    have := congrArg (fun s : String => s.toList.length) h
    simp at this
  unfold Fvapi.Store.ModelIO.joined
  rw [ite_eq_right some', ite_eq_right (more _ _ some')]
  unfold objectPath spaceName shardName fileName
  cases key.space <;> rfl

theorem hex_width : ∀ {l : List Char}, (∀ c ∈ l, lowerHex c = true) →
    N22Fixture.Split.width l = l.length
  | [], _ => rfl
  | c :: l, hex => by
    have : c.utf8Size = 1 := by
      rw [Char.utf8Size_eq_one_iff]
      have := Formats.hex_ascii c (hex c List.mem_cons_self)
      exact UInt32.le_iff_toNat_le.mpr (by show c.toNat ≤ 127; omega)
    rw [N22Fixture.Split.width, hex_width fun c inside => hex c (List.mem_cons_of_mem _ inside),
      this, List.length_cons, Nat.add_comm]

theorem hex_long {n : Nat} {s : String} (hex : Hex n s) : s.toList.length = n := by
  have size := hex.1
  rw [← String.ofList_toList (s := s), N22Fixture.Split.utf8ByteSize_ofList,
    hex_width (List.all_eq_true.mp hex.2)] at size
  exact size

theorem hex_take {n l : Nat} {s : String} (hex : Hex n s) (less : l ≤ n) :
    Hex l (String.ofList (s.toList.take l)) := by
  have long := hex_long hex
  refine ⟨?_, ?_⟩
  · rw [N22Fixture.Split.utf8ByteSize_ofList, hex_width fun c inside =>
      List.all_eq_true.mp hex.2 c (List.mem_of_mem_take inside), List.length_take]
    omega
  · rw [List.all_eq_true]
    intro c inside
    rw [String.toList_ofList] at inside
    exact List.all_eq_true.mp hex.2 c (List.mem_of_mem_take inside)

theorem hex_drop {n l : Nat} {s : String} (hex : Hex n s) :
    Hex (n - l) (String.ofList (s.toList.drop l)) := by
  have long := hex_long hex
  refine ⟨?_, ?_⟩
  · rw [N22Fixture.Split.utf8ByteSize_ofList, hex_width fun c inside =>
      List.all_eq_true.mp hex.2 c (List.mem_of_mem_drop inside), List.length_drop]
    omega
  · rw [List.all_eq_true]
    intro c inside
    rw [String.toList_ofList] at inside
    exact List.all_eq_true.mp hex.2 c (List.mem_of_mem_drop inside)

/-- A digest as the store writes one. -/
def Named (key : ObjectKey) : Prop := Hex 64 key.digest.hex

theorem Named.shard {key : ObjectKey} (named : Named key) : Hex 2 (shardName key) :=
  hex_take named (by decide)

theorem Named.file {key : ObjectKey} (named : Named key) : Hex 62 (fileName key) :=
  hex_drop (l := 2) named

/-- The directories of the two spaces. -/
abbrev Spaces := Space → FvapiSpec.Store.Inode

/-- An object under its name, its shard's own name not covered yet. -/
def Put (honest : Prop) (above : Spaces) (key : ObjectKey) (bytes : Fvapi.Store.Bytes)
    (p : Disk) : Prop :=
  Placed honest (above key.space) (shardName key) (fileName key) bytes.data.toList p

/-- An object of the store, on its disk for good while no barrier has failed. -/
def Holds (honest : Prop) (above : Spaces) (key : ObjectKey) (bytes : Fvapi.Store.Bytes)
    (p : Disk) : Prop :=
  ∃ folder inode, Lasts honest (above key.space) (shardName key) (fileName key) bytes.data.toList
    folder inode p

section Kept

variable {honest : Prop} {above : Spaces} {key : ObjectKey} {bytes : Fvapi.Store.Bytes}

theorem kept_put (named : Named key) : Kept (Put honest above key bytes) :=
  kept_placed (hex_lasting named.shard) (hex_lasting named.file)

theorem kept_holds (named : Named key) : Kept (Holds honest above key bytes) := by
  rintro k next call answer whole careful inside ⟨folder, inode, lasts⟩
  exact ⟨folder, inode, kept_lasts (hex_lasting named.shard) (hex_lasting named.file) whole careful
    inside lasts⟩

end Kept

theorem names_apart {one two : ObjectKey} (named : Named one) (named' : Named two) :
    shardName one ≠ fileName two := by
  intro same
  have first := hex_long named.shard
  rw [same, hex_long named'.file] at first
  cases first

/-- An object's key is its space + the two names on the way to its file. -/
theorem key_names {one two : ObjectKey} (space : one.space = two.space)
    (shard : shardName one = shardName two) (file : fileName one = fileName two) : one = two := by
  have first : one.digest.hex.toList.take 2 = two.digest.hex.toList.take 2 :=
    String.ofList_inj.mp shard
  have second : one.digest.hex.toList.drop 2 = two.digest.hex.toList.drop 2 :=
    String.ofList_inj.mp file
  have whole : one.digest.hex = two.digest.hex := String.toList_inj.mp (by
    rw [← List.take_append_drop 2 one.digest.hex.toList, first, second, List.take_append_drop])
  obtain ⟨_, ⟨_⟩⟩ := one
  obtain ⟨_, ⟨_⟩⟩ := two
  cases space
  cases whole
  rfl

/-- The places of these objects are free: every shard that is there is a directory of its own on the
store's file system, without a temporary file + without theirs. -/
structure Spare (above : Spaces) (keys : ObjectKey → Prop) (live : FvapiSpec.Store.Image) :
    Prop where
  spaces : (above .record).id ≠ (above .blob).id
  shard : ∀ key, Named key → ∀ inode,
    live.binding (above key.space).id (shardName key) = some inode →
    ∃ folder, live.inode inode = some folder ∧ folder.kind = .directory ∧
      folder.device = (above key.space).device ∧
        ∀ label, Temporary label → live.binding inode label = none
  own : ∀ one two, Named one → Named two → ∀ inode,
    live.binding (above one.space).id (shardName one) = some inode →
    live.binding (above two.space).id (shardName two) = some inode →
      one.space = two.space ∧ shardName one = shardName two
  free : ∀ key, keys key → Named key ∧ ∀ inode,
    live.binding (above key.space).id (shardName key) = some inode →
      live.binding inode (fileName key) = none

section Spare

variable {above : Spaces} {keys : ObjectKey → Prop} {old live : FvapiSpec.Store.Image}

theorem Spare.room (spare : Spare above keys live) {key : ObjectKey} (wanted : keys key) :
    Room (above key.space) (shardName key) (fileName key) live := by
  intro inode named
  obtain ⟨here, free⟩ := spare.free key wanted
  obtain ⟨folder, there, kind, device, clear⟩ := spare.shard key here inode named
  refine ⟨folder, there, kind, device, fun label which => ?_⟩
  rcases which with rfl | temporary
  · exact free inode named
  · exact clear label temporary

/-- One of them in its place, the others' are as free as before. -/
theorem Spare.next (spare : Spare above keys old) {key : ObjectKey} (wanted : keys key)
    (told : Told (above key.space).id (shardName key) (fileName key) old live)
    (kept : ∀ node : FvapiSpec.Store.Inode, old.inode node.id = some node →
      node.kind = .directory → live.inode node.id = some node)
    (placed : ∀ inode, live.binding (above key.space).id (shardName key) = some inode →
      ∃ folder, live.inode inode = some folder ∧ folder.kind = .directory ∧
        folder.device = (above key.space).device) :
    Spare above (fun other => keys other ∧ other ≠ key) live := by
  have named := (spare.free key wanted).1
  have apart : ∀ {one two : Space}, (above one).id = (above two).id → one = two := by
    intro one two same
    cases one <;> cases two
    · rfl
    · exact absurd same.symm spare.spaces
    · exact absurd same spare.spaces
    · rfl
  -- A shard's name is an old one, or this object's.
  have split : ∀ {other : ObjectKey} {inode : Nat}, Named other →
      live.binding (above other.space).id (shardName other) = some inode →
      old.binding (above other.space).id (shardName other) = some inode ∨
        other.space = key.space ∧ shardName other = shardName key := by
    intro other inode named' is
    refine (told.adds _ _ _ is).imp_right fun new => ?_
    rcases new with ⟨same, label⟩ | ⟨_, label⟩
    · exact ⟨apart same, label⟩
    · exact absurd label (names_apart named' named)
  have mine : ∀ {other : ObjectKey} {inode : Nat}, other.space = key.space →
      shardName other = shardName key →
      live.binding (above other.space).id (shardName other) = some inode →
      live.binding (above key.space).id (shardName key) = some inode := by
    intro other inode space shard is
    rw [← space, ← shard]
    exact is
  have own : ∀ one two, Named one → Named two → ∀ inode,
      live.binding (above one.space).id (shardName one) = some inode →
      live.binding (above two.space).id (shardName two) = some inode →
        one.space = two.space ∧ shardName one = shardName two := by
    intro one two named1 named2 inode is1 is2
    rcases split named1 is1 with old1 | ⟨space1, shard1⟩ <;>
      rcases split named2 is2 with old2 | ⟨space2, shard2⟩
    · exact spare.own one two named1 named2 inode old1 old2
    · rcases told.shard inode (mine space2 shard2 is2) with before | unused
      · obtain ⟨space, shard⟩ := spare.own one key named1 named inode old1 before
        exact ⟨space.trans space2.symm, shard.trans shard2.symm⟩
      · exact absurd old1 (unused _ _).1
    · rcases told.shard inode (mine space1 shard1 is1) with before | unused
      · obtain ⟨space, shard⟩ := spare.own two key named2 named inode old2 before
        exact ⟨space1.trans space.symm, shard1.trans shard.symm⟩
      · exact absurd old2 (unused _ _).1
    · exact ⟨space1.trans space2.symm, shard1.trans shard2.symm⟩
  refine ⟨spare.spaces, fun other named' inode is => ?_, own, fun other wanted' => ?_⟩
  · -- Below it nothing is new but the object's file.
    have clear : ∀ label, Temporary label → old.binding inode label = none →
        live.binding inode label = none := by
      intro label temporary before
      refine told.adds.free before ?_
      rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact hex_lasting named.shard temporary
      · exact hex_lasting named.file temporary
    rcases split named' is with before | ⟨space, shard⟩
    · obtain ⟨folder, there, kind, device, free⟩ := spare.shard other named' inode before
      obtain rfl := (NativeKernel.inode_some there).2
      exact ⟨folder, kept folder there kind, kind, device,
        fun label temporary => clear label temporary (free label temporary)⟩
    · have is := mine space shard is
      obtain ⟨folder, there, kind, device⟩ := placed inode is
      refine ⟨folder, there, kind, by rw [device, space], fun label temporary =>
        clear label temporary ?_⟩
      rcases told.shard inode is with before | unused
      · obtain ⟨_, _, _, _, free⟩ := spare.shard key named inode before
        exact free label temporary
      · exact (unused 0 label).2
  · obtain ⟨named', free⟩ := spare.free other wanted'.1
    refine ⟨named', fun inode is => told.adds.free ?_ ?_⟩
    · rcases split named' is with before | ⟨space, shard⟩
      · exact free inode before
      · rcases told.shard inode (mine space shard is) with before | unused
        · exact free inode (by rw [space, shard]; exact before)
        · exact (unused 0 _).2
    · rintro (⟨_, label⟩ | ⟨above', label⟩)
      · exact names_apart named named' label.symm
      · obtain ⟨space, shard⟩ := own other key named' named inode is above'
        exact wanted'.2 (key_names space shard label)

end Spare

/-- No name that a job of the store's objects brings is a temporary one or CURRENT. -/
def Plain (_ : Nat) (label : String) : Prop := ¬ Temporary label ∧ label ≠ "CURRENT"

theorem _root_.FvapiProof.Store.CrashJob.Told.plain {above : Nat} {key : ObjectKey}
    (named : Named key)
    {old live : FvapiSpec.Store.Image}
    (told : Told above (shardName key) (fileName key) old live) : Adds Plain old live :=
  told.adds.less fun _ _ new => .inr (by
    rcases new with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hex_lasting named.shard, fun same =>
        hex_free named.shard (c := 'C') (by decide) (by rw [same]; decide)⟩
    · exact ⟨hex_lasting named.file, fun same =>
        hex_free named.file (c := 'C') (by decide) (by rw [same]; decide)⟩)

/-- The directories that were there are still there. -/
def Dirs (old : FvapiSpec.Store.Image) (p : Disk) : Prop :=
  ∀ node : FvapiSpec.Store.Inode, old.inode node.id = some node → node.kind = .directory →
    p.live.inode node.id = some node

theorem kept_dirs {old : FvapiSpec.Store.Image} : Kept (Dirs old) :=
  fun whole careful inside dirs node there kind =>
    (kept_node whole careful inside ⟨.inl kind, dirs node there kind⟩).2

/-- The file jobs of a list of objects. -/
def jobs (role : String) (mode : NamespaceMode) (published : List String)
    (items : List CacheEntry) : List Instruction :=
  items.map fun item => .file ⟨objectPath item.key, item.bytes, role, mode, .immutable published⟩

section Steps

variable {hash : Hash} {sick : Prop} {rest : List Instruction} {t : List Open} {honest : Prop}
  {top : Space → Open} {above : Spaces}

/-- What a machine that works needs for these objects' jobs. -/
structure Fits (above : Spaces) (keys : ObjectKey → Prop) (items : List CacheEntry)
    (m : MachineOf Held) (k : Kernel) : Prop where
  untaped : m.persistence.taped = false
  spare : Spare above keys k.disk.live
  wanted : ∀ item ∈ items, keys item.key
  once : (items.map CacheEntry.key).Nodup

/-- What they leave on it: room for the others, no other name taken. -/
structure Left (above : Spaces) (keys : ObjectKey → Prop) (items : List CacheEntry)
    (old live : FvapiSpec.Store.Image) : Prop where
  spare : Spare above (fun key => keys key ∧ ∀ item ∈ items, item.key ≠ key) live
  plain : Adds Plain old live

/-- Every object's file, one after the other. -/
theorem jobs_keeps {role : String} {mode : NamespaceMode} {published : List String}
    (device : ∀ space, Device t (above space).device)
    (other : "snapshot.installed" ∉ published) (plain' : role ≠ "lock") :
    ∀ (items : List CacheEntry) {I : Disk → Prop} {keys : ObjectKey → Prop}
      {done : MachineOf Held → Kernel → Prop} {m : MachineOf Held} {k : Kernel}, Kept I →
      (∀ space, Owned found I t (spaceName space) (top space) (above space)) →
      (∀ p, I p → Tree p) → (∀ item ∈ items, Named item.key) → At I m k t → Free m →
      (honest → k.honest = true) → sick ∨ Fits above keys items m k →
      m.program = jobs role mode published items ++ rest →
      (∀ (m' : MachineOf Held) (k' : Kernel), core m' = core m → Free m' →
        m'.program = rest → k'.honest = k.honest →
        sick ∨ Left above keys items k.disk.live k'.disk.live → At I m' k' t →
        (∀ item ∈ items, Put honest above item.key item.bytes k'.disk) →
        Keeps hash sick (Mine found) (Good I) done m' k') →
      Keeps hash sick (Mine found) (Good I) done m k
  | [], I, keys, done, m, k, _, _, _, _, at', free, _, fits, head, next =>
    next m k rfl free head rfl (fits.imp_right fun fits => ⟨{ fits.spare with
      free := fun key wanted => fits.spare.free key wanted.1 }, .same rfl⟩) at'
        (fun _ h => by cases h)
  | item :: items, I, keys, done, m, k, closed, under, tree, named, at', free, is, fits, head,
      next => by
    have here := named item List.mem_cons_self
    refine stronger (J := fun p => I p ∧ Dirs k.disk.live p) (reached := fun m' k' =>
        core m' = core m ∧ Free m' ∧ m'.program = jobs role mode published items ++ rest ∧
        k'.honest = k.honest ∧ At I m' k' t ∧ Put honest above item.key item.bytes k'.disk ∧
        (sick ∨ Fits above (fun key => keys key ∧ key ≠ item.key) items m' k' ∧
          Adds Plain k.disk.live k'.disk.live))
      (fun _ both => both.1) ?_ ?_
    · refine job_keeps (kept_and closed kept_dirs)
        ((under item.key.space).wider fun _ both => both.1) plain' (device item.key.space)
        (fun p holds => (tree p holds.1).apart) (hex_component here.shard (by decide))
        (hex_lasting here.shard) (hex_free here.shard (by decide)) ?_
        (hex_component here.file (by decide)) (hex_lasting here.file)
        (hex_free here.file (by decide)) ?_ (objectPath_joined item.key) rfl other
        ⟨at'.whole, ⟨at'.holds, fun _ there _ => there⟩, at'.table⟩ free is
        (fits.imp_right Fits.untaped)
        (fits.imp_right fun fits => fits.spare.room (fits.wanted item List.mem_cons_self))
        head ?_
      · intro same
        exact hex_free here.shard (c := 'C') (by decide) (by rw [same]; decide)
      · intro same
        exact hex_free here.file (c := 'C') (by decide) (by rw [same]; decide)
      intro m1 k1 core1 free1 program1 honest1 told1 at1 placed
      refine .reach ⟨core1, free1, program1, honest1, ⟨at1.whole, at1.holds.1, at1.table⟩, placed,
        ?_⟩
      rcases fits with sick' | fits
      · exact .inl sick'
      refine told1.imp_right fun told => ?_
      have once := List.nodup_cons.mp fits.once
      refine ⟨⟨(core_of core1 (fun m => m.persistence.taped) fun _ => rfl).trans fits.untaped,
        fits.spare.next (fits.wanted item List.mem_cons_self) told at1.holds.2 ?_,
        fun item' inside => ⟨fits.wanted item' (List.mem_cons_of_mem _ inside), fun same =>
          once.1 (same ▸ List.mem_map_of_mem inside)⟩, once.2⟩, told.plain here⟩
      intro inode bound
      obtain ⟨folder, _, named', live, kind, device, _⟩ := placed
      rw [named'] at bound
      cases bound
      exact ⟨folder, live, kind, device⟩
    rintro m1 k1 ⟨core1, free1, program1, honest1, at1, placed, told1⟩
    refine stronger (J := fun p => I p ∧ Put honest above item.key item.bytes p)
      (reached := fun m' k' => core m' = core m ∧ Free m' ∧ m'.program = rest ∧
        k'.honest = k.honest ∧ (sick ∨ Left above keys (item :: items) k.disk.live k'.disk.live) ∧
        At I m' k' t ∧ ∀ item' ∈ item :: items, Put honest above item'.key item'.bytes k'.disk)
      (fun _ both => both.1) ?_
      fun m' k' ⟨core', free', program', honest', left, at'', all⟩ =>
        next m' k' core' free' program' honest' left at'' all
    refine jobs_keeps (I := fun p => I p ∧ Put honest above item.key item.bytes p) device other
      plain' items (kept_and closed (kept_put here))
      (fun space => (under space).wider fun _ holds => holds.1)
      (fun p holds => tree p holds.1)
        (fun item' inside => named item' (List.mem_cons_of_mem _ inside))
      ⟨at1.whole, ⟨at1.holds, placed⟩, at1.table⟩ free1 (fun h => honest1.trans (is h))
      (told1.imp_right And.left) program1 ?_
    intro m2 k2 core2 free2 program2 honest2 left2 at2 all
    refine .reach ⟨core2.trans core1, free2, program2, honest2.trans honest1, ?_,
      ⟨at2.whole, at2.holds.1, at2.table⟩, fun item' inside => ?_⟩
    · rcases told1 with sick' | told1
      · exact .inl sick'
      refine left2.imp_right fun left => ⟨{ left.spare with
        free := fun key wanted => left.spare.free key ⟨⟨wanted.1, fun same =>
          wanted.2 item List.mem_cons_self same.symm⟩, fun item' inside =>
            wanted.2 item' (List.mem_cons_of_mem _ inside)⟩ },
        (told1.2.trans left.plain).less fun _ _ new => .inr (new.elim (fun h => h) fun h => h)⟩
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact at2.holds.2
      · exact all item' inside

/-- A space's barrier: what was put there stays there. -/
theorem barrier_keeps {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop} (closed : Kept I)
    {space : Space} (under : Owned found I t (spaceName space) (top space) (above space))
    {role : String} {items : List CacheEntry} {m : MachineOf Held} {k : Kernel} (at' : At I m k t)
    (free : Free m) (is : honest → k.honest = true)
    (head : m.program = .before (.syncDirectory (spaceName space) role) :: rest)
    (put : ∀ item ∈ items, item.key.space = space → Put honest above item.key item.bytes k.disk)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), plain m' = plain m →
      m'.program = rest → k'.honest = k.honest → k'.disk.live = k.disk.live → At I m' k' t →
      (∀ item ∈ items, item.key.space = space → Holds honest above item.key item.bytes k'.disk) →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  have live := under.live k.disk at'.holds
  refine sync_keeps closed (.inr ⟨_, _, rfl⟩)
    (at'.node under.inside (by rw [under.inode]; exact live))
    (.inr under.kind) (.inl (under.guard.guarded at')) at' head free.first ?_ ?_
  · obtain ⟨d, holder, seen⟩ := at'.table.holder under.latest
    simp only [CrashTable.view, Open.view, Prod.mk.injEq] at seen
    show (Held.holder m (spaceName space)).map _ = _
    rw [holder]
    exact congrArg (fun fd => some (Files.Call.sync fd)) seen.2.1
  · intro m' plain' program' at''
    refine next m' _ plain' program' rfl (synced_live _ _) at'' fun item inside here => ?_
    have := put item inside here
    unfold Put at this
    rw [here] at this
    unfold Holds
    rw [here]
    exact Lasts.of_placed at'.whole live under.kind is this

/-- Objects published + covered: their files, then the barriers of both spaces. -/
theorem objects_keeps {role : String} {mode : NamespaceMode} {published : List String}
    {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop} (closed : Kept I)
    (under : ∀ space, Owned found I t (spaceName space) (top space) (above space))
    (device : ∀ space, Device t (above space).device) (tree : ∀ p, I p → Tree p)
    (other : "snapshot.installed" ∉ published) (plain' : role ≠ "lock") {items : List CacheEntry}
    {keys : ObjectKey → Prop} (named : ∀ item ∈ items, Named item.key) {m : MachineOf Held}
    {k : Kernel} (at' : At I m k t) (free : Free m) (is : honest → k.honest = true)
    (fits : sick ∨ Fits above keys items m k)
    (head : m.program = jobs role mode published items ++
      (.before (.syncDirectory "records" "records") :: .before (.syncDirectory "blobs" "blobs") ::
        rest))
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), core m' = core m → Free m' →
      m'.program = rest → k'.honest = k.honest →
      sick ∨ Left above keys items k.disk.live k'.disk.live → At I m' k' t →
      (∀ item ∈ items, Holds honest above item.key item.bytes k'.disk) →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  refine jobs_keeps device other plain' items closed under tree named at' free is fits head ?_
  intro m1 k1 core1 free1 program1 honest1 left1 at1 put1
  -- What is put stays put under the next barriers, + what holds holds.
  let J : Disk → Prop := fun p => I p ∧ ∀ item ∈ items, Put honest above item.key item.bytes p
  let K : Disk → Prop := fun p => J p ∧
    ∀ item ∈ items, item.key.space = .record → Holds honest above item.key item.bytes p
  have closedJ : Kept J := by
    rintro k next call answer whole careful inside ⟨holds, all⟩
    exact ⟨closed whole careful inside holds,
      fun item member => kept_put (named item member) whole careful inside (all item member)⟩
  have closedK : Kept K := by
    rintro k next call answer whole careful inside ⟨holds, all⟩
    exact ⟨closedJ whole careful inside holds, fun item member here =>
      kept_holds (named item member) whole careful inside (all item member here)⟩
  have weaken : ∀ {J : Disk → Prop} (space : Space), (∀ p, J p → I p) →
      Owned found J t (spaceName space) (top space) (above space) := fun space wider =>
    (under space).wider wider
  refine stronger (J := J) (reached := fun m' k' => core m' = core m ∧ Free m' ∧
      m'.program = rest ∧ k'.honest = k.honest ∧ k'.disk.live = k1.disk.live ∧ At I m' k' t ∧
      ∀ item ∈ items, Holds honest above item.key item.bytes k'.disk) (fun _ both => both.1) ?_
    fun m' k' ⟨core', free', program', honest', live', at'', all⟩ =>
      next m' k' core' free' program' honest' (by rw [live']; exact left1) at'' all
  refine barrier_keeps (space := .record) (items := items) closedJ (weaken .record fun _ holds =>
    holds.1) ⟨at1.whole,
      ⟨at1.holds, put1⟩, at1.table⟩ free1 (fun h => honest1.trans (is h)) program1
    (fun item member _ => put1 item member) ?_
  intro m2 k2 plain2 program2 honest2 live2 at2 holds2
  refine stronger (J := K) (reached := fun m' k' => core m' = core m ∧ Free m' ∧
      m'.program = rest ∧ k'.honest = k.honest ∧ k'.disk.live = k1.disk.live ∧ At I m' k' t ∧
      ∀ item ∈ items, Holds honest above item.key item.bytes k'.disk) (fun _ both => both.1) ?_
    fun _ _ reached => .reach reached
  refine barrier_keeps (space := .blob) (items := items) closedK (weaken .blob fun _ holds =>
    holds.1.1) ⟨at2.whole, ⟨at2.holds, holds2⟩, at2.table⟩ (free1.plain plain2)
    (fun h => honest2.trans (honest1.trans (is h))) program2
    (fun item member _ => at2.holds.2 item member) ?_
  intro m3 k3 plain3 program3 honest3 live3 at3 holds3
  refine .reach ⟨(core_plain (plain3.trans plain2)).trans core1,
    (free1.plain plain2).plain plain3, program3, honest3.trans (honest2.trans honest1),
    live3.trans live2, ⟨at3.whole, at3.holds.1.1, at3.table⟩, fun item member => ?_⟩
  cases here : item.key.space with
  | blob => exact holds3 item member here
  | record => exact at3.holds.2 item member here

end Steps

end FvapiProof.Store.CrashObjects
