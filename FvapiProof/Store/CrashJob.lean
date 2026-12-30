import FvapiProof.Store.CrashPublish

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.joined Fvapi.Store.ModelIO.calls
  Fvapi.Store.ModelIO.chunks Fvapi.Store.ModelIO.publishFile Fvapi.Store.ModelIO.finishFile
  Fvapi.Store.ModelIO.parentRole from Fvapi.Store.ModelIO

/-! U4B, B5: a file job from its directory to its lasting name (contract
`docs/contracts/U4B-native.md` § 4). `Placed` = what it leaves: the object's shard in its directory,
the file in the shard, both of them safe but for the shard's own name, which the directory's barrier
covers later. -/
namespace FvapiProof.Store.CrashJob

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Legal after)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashWrite FvapiProof.Store.CrashPath FvapiProof.Store.CrashDisk
  FvapiProof.Store.CrashNames FvapiProof.Store.CrashTemp FvapiProof.Store.CrashPublish

variable {found : FvapiSpec.Store.Image}

section Steps

variable {hash : Hash} {sick : Prop} {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {m : MachineOf Held} {k : Kernel}
  {parent : String} {o : Open} {folder : FvapiSpec.Store.Inode} {job : FileJob}

/-- Names of points passed: nothing but what is recorded changes. -/
theorem phases_keeps {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} :
    ∀ {names : List String} {m : MachineOf Held},
    "snapshot.installed" ∉ names → At I m k t → m.program = names.map .phase ++ rest →
    (∀ (m' : MachineOf Held), plain m' = plain m → m'.program = rest → At I m' k t →
      Keeps hash sick ask (Good I) done m' k) → Keeps hash sick ask (Good I) done m k
  | [], m, _, at', head, next => next m rfl head at'
  | name :: names, m, other, at', head, next => by
    refine hook_keeps (.phase (name := name) fun is => other (is ▸ List.mem_cons_self)) head
      ⟨_, at'⟩ fun m1 plain1 program1 _ => ?_
    exact phases_keeps (fun inside => other (List.mem_cons_of_mem _ inside)) (at'.same plain1)
      program1 fun m2 plain2 program2 at2 => next m2 (plain2.trans plain1) program2 at2

/-- A job's file, made + written under a temporary name. -/
theorem body_keeps (closed : Kept I) (under : Owned found I t parent o folder)
    (device : Device t folder.device) (plain' : job.role ≠ "lock") (at' : At I m k t)
      (free : Free m) (active : m.activeJob = some job)
    (untaped : sick ∨ m.persistence.taped = false) (swept : sick ∨ Swept k.disk.live folder.id)
    (head : m.program = .getTemp parent job.role 8 :: .buildFile job :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (temp : String) (id file inode : Nat)
      (facts : Files.Facts), Temporary temp → Files.Component temp → core m' = core m →
      m'.activeJob = some job → Free m' → k'.honest = k.honest →
      sick ∨ Adds (One folder.id temp) k.disk.live k'.disk.live →
      m'.program = Fvapi.Store.ModelIO.publishFile job
        (Fvapi.Store.ModelIO.joined parent temp) ++ rest → (∀ other ∈ t, other.inode ≠ inode) →
      found.inode inode = none →
      At I m' k' (t ++ [⟨id, file, "file", job.role, own (Fvapi.Store.ModelIO.joined parent temp),
        inode, job.bytes.size, some facts, false⟩]) →
      Loaded k' folder.id temp inode folder.device job.bytes.data.toList →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  refine temp_keeps closed under plain' at' free untaped
    (swept.imp_right fun clear => ⟨by decide, clear⟩) head ?_
  intro m1 k1 id file inode temp temporary component core1 active1 free1 temp1 program1
    honest1 given1 mine1 at1 loaded1 names1
  refine step_keeps program1 (fun _ _ _ _ h => by cases h) ⟨_, at1⟩ (m' := { m1 with
      program := .before (.stat "file" .regular) :: (Fvapi.Store.ModelIO.chunks
        (job.bytes.size / 1073741824 + 1) job.bytes ++ (Fvapi.Store.ModelIO.publishFile job
          (Fvapi.Store.ModelIO.joined parent temp) ++ rest)) }) ?_ ?_
  · unfold Fvapi.Store.ModelIO.action
    dsimp only
    rw [temp1]
    simp only [Fvapi.Store.ModelIO.calls, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc]
    rfl
  generalize is : ({ m1 with program := .before (.stat "file" .regular) ::
    (Fvapi.Store.ModelIO.chunks (job.bytes.size / 1073741824 + 1) job.bytes ++
      (Fvapi.Store.ModelIO.publishFile job (Fvapi.Store.ModelIO.joined parent temp) ++ rest)) } :
        MachineOf Held) = m2
  have at2 : At I m2 k1 (t ++ [⟨id, file, "file", job.role,
      own (Fvapi.Store.ModelIO.joined parent temp), inode, 0, none, false⟩]) :=
    ⟨at1.whole, at1.holds, by
      rw [← is]; exact at1.table.keeps rfl rfl rfl rfl at1.table.buffers rfl rfl⟩
  have same2 : Same m1 m2 := by rw [← is]; exact ⟨rfl, rfl, rfl, rfl⟩
  have there2 := at2.node (List.mem_append_right _ List.mem_cons_self) loaded1.node
  have inner : own (Fvapi.Store.ModelIO.joined parent temp) ≠ "" := joined_inner component.1 (by
    obtain ⟨x, rfl⟩ := temporary
    exact temporary_other)
  refine stat_keeps closed rfl there2 (.inr ⟨rfl, fun facts same => .inr (.inr (by
      rw [same]; exact device.more inner))⟩) at2 (by rw [← is]) (free1.same same2).first ?_
  intro m3 facts _ _ _ _ work3 program3 at3
  have same3 := same2.trans (.work work3)
  refine chunks_keeps closed under.guard temporary (job.bytes.size / 1073741824 + 1)
    (by have := Nat.div_add_mod job.bytes.size 1073741824; omega) at3 rfl mine1 rfl loaded1 program3
    (free1.same same3).first ?_
  intro m4 k4 work4 program4 honest4 names4 at4 loaded4
  have same4 := same3.trans (.work work4)
  refine next m4 k4 temp id file inode facts temporary component
    (same4.core.trans core1) (same4.job.trans (active1.trans active)) (free1.same same4)
    (honest4.trans honest1) (names1.imp_right fun adds => (adds.trans (.same names4)).less
      fun _ _ new => new.elim .inr False.elim) program4 given1 mine1 ?_ loaded4.toLoaded
  have : 0 + job.bytes.size = job.bytes.size := Nat.zero_add _
  rw [← this]
  exact at4

/-- What an immutable file's job leaves: its shard in the directory, the file in the shard, both
safe but for the shard's own name. -/
def Placed (honest : Prop) (above : FvapiSpec.Store.Inode) (shard name : String)
    (bytes : List UInt8) (p : Disk) : Prop :=
  ∃ (folder : FvapiSpec.Store.Inode) (inode : Nat), p.live.binding above.id shard = some folder.id ∧
    p.live.inode folder.id = some folder ∧ folder.kind = .directory ∧
    folder.device = above.device ∧ Filed honest folder.id name above.device bytes inode p ∧
    (honest → Stays p folder.id name (· = inode))

theorem kept_placed {honest : Prop} {above : FvapiSpec.Store.Inode} {shard name : String}
    {bytes : List UInt8} (shardLasting : ¬ Temporary shard) (lasting : ¬ Temporary name) :
    Kept (Placed honest above shard name bytes) := by
  intro k next call answer whole careful inside
  rintro ⟨folder, inode, named, live, kind, device, filed, stays⟩
  exact ⟨folder, inode, kept_binding shardLasting whole careful inside named,
    (kept_node whole careful inside ⟨.inl kind, live⟩).2, kind, device,
    kept_filed lasting whole careful inside filed,
    fun h => kept_stays lasting whole careful inside (stays h)⟩

/-- What the steps inside a shard keep besides: the shard. -/
def Inside (I : Disk → Prop) (above sh : FvapiSpec.Store.Inode) (shard : String) (p : Disk) :
    Prop :=
  I p ∧ p.live.binding above.id shard = some sh.id ∧ Firm p sh ∧ p.live.inode sh.id = some sh

theorem kept_inside {above sh : FvapiSpec.Store.Inode} {shard : String} (closed : Kept I)
    (lasting : ¬ Temporary shard) : Kept (Inside I above sh shard) := by
  intro k next call answer whole careful inside
  rintro ⟨holds, named, live⟩
  exact ⟨closed whole careful inside holds, kept_binding lasting whole careful inside named,
    kept_node whole careful inside live⟩

/-- Where a job may put its file: the shard, if it is there, is a directory on the store's file
system, without that file, without a temporary one. -/
def Room (above : FvapiSpec.Store.Inode) (shard name : String) (live : FvapiSpec.Store.Image) :
    Prop :=
  ∀ inode, live.binding above.id shard = some inode → ∃ folder, live.inode inode = some folder ∧
    folder.kind = .directory ∧ folder.device = above.device ∧
    ∀ label, label = name ∨ Temporary label → live.binding inode label = none

/-- No name leads to this number, none is below it. -/
def Unused (live : FvapiSpec.Store.Image) (inode : Nat) : Prop :=
  ∀ folder label, live.binding folder label ≠ some inode ∧ live.binding inode label = none

theorem next_unused {k : Kernel} (whole : NativeKernel.Whole k.disk k.next) :
    Unused k.disk.live k.next := by
  refine fun folder label => ⟨fun named => ?_, next_empty whole label⟩
  obtain ⟨binding, inside, same⟩ := Option.map_eq_some_iff.mp named
  have := whole.names binding (List.mem_of_find?_eq_some inside)
  omega

/-- The names that a job brings: its shard's + its file's. -/
def Brings (above : Nat) (shard name : String) (live : FvapiSpec.Store.Image) (folder : Nat)
    (label : String) : Prop :=
  One above shard folder label ∨ live.binding above shard = some folder ∧ label = name

/-- What a job leaves of the names on a machine that works: its own two are new, its shard was there
before or has a new number. -/
structure Told (above : Nat) (shard name : String) (old live : FvapiSpec.Store.Image) : Prop where
  adds : Adds (Brings above shard name live) old live
  shard : ∀ inode, live.binding above shard = some inode →
    old.binding above shard = some inode ∨ Unused old inode

/-- An object's file, from its shard's making to its shard's barrier. -/
theorem job_keeps {honest : Prop} (closed : Kept I) {space shard name : String} {top : Open}
    {above : FvapiSpec.Store.Inode} (under : Owned found I t space top above)
    (plain' : job.role ≠ "lock") (device : Device t above.device)
    (tree : ∀ p, I p → ∀ directory label, p.live.binding directory label ≠ some p.parent)
    (shardComponent : Files.Component shard) (shardLasting : ¬ Temporary shard)
    (shardDollar : '$' ∉ shard.toList) (shardCurrent : shard ≠ "CURRENT")
    (component : Files.Component name)
    (lasting : ¬ Temporary name) (dollar : '$' ∉ name.toList) (current : name ≠ "CURRENT")
    (path : job.path = Fvapi.Store.ModelIO.joined (Fvapi.Store.ModelIO.joined space shard) name)
    {published : List String} (purpose : job.purpose = .immutable published)
    (other : "snapshot.installed" ∉ published)
    (at' : At I m k t) (free : Free m) (is : honest → k.honest = true)
    (untaped : sick ∨ m.persistence.taped = false) (room : sick ∨ Room above shard name k.disk.live)
    (head : m.program = .file job :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), core m' = core m → Free m' →
      m'.program = rest → k'.honest = k.honest →
      sick ∨ Told above.id shard name k.disk.live k'.disk.live →
      At I m' k' t → Placed honest above shard name job.bytes.data.toList k'.disk →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  obtain ⟨parent, isParent⟩ : ∃ parent, parent = Fvapi.Store.ModelIO.joined space shard := ⟨_, rfl⟩
  rw [← isParent] at path
  have parentPath' : parentPath job.path = parent := by
    rw [path, parentPath_joined component.2.2.2.1 component.1]
  obtain ⟨some', root, up⟩ := joined_plain (parent := space) shardDollar shardComponent.1
  rw [← isParent] at some' root up
  have ownParent : own parent = parent := ite_eq_right root
  have shardOther : shard ≠ "$root" := by rintro rfl; exact shardDollar (by decide)
  refine inner_keeps head (fun _ _ _ _ h => by cases h) ⟨t, at'⟩ (fun _ _ broke => by
    unfold Fvapi.Store.ModelIO.action at broke
    simp only [parentPath', some', ↓reduceIte] at broke
    cases broke) fun m1 ran => ?_
  have ran' : m1 = { m with
      program := .before (.mkdir parent (Fvapi.Store.ModelIO.parentRole job) false) ::
        .before (.openDirectory parent "shard" (Fvapi.Store.ModelIO.parentRole job)) ::
        .before (.stat "shard" .directory) :: .fileBody job :: rest } := by
    unfold Fvapi.Store.ModelIO.action at ran
    simp only [parentPath', some', ↓reduceIte] at ran
    rw [← Except.ok.inj ran]
    rfl
  have same1 : Same m m1 := by rw [ran']; exact ⟨rfl, rfl, rfl, rfl⟩
  have at1 : At I m1 k t := ⟨at'.whole, at'.holds, by
    rw [ran']; exact at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩
  obtain ⟨d1, place1, file1, _⟩ := under.place at1 shardComponent shardOther
  rw [← isParent] at place1
  refine mkdir_keeps closed (under.below at1) (under.inner k.disk at1.holds) under.guard
    shardComponent shardCurrent shardLasting at1 (by rw [ran']) (free.same same1).first (by
      show (Held.place m1 _).map _ = _
      rw [place1, ← file1]
      rfl) ?_
  intro m2 k2 plain2 program2 honest2 _ told2 at2
  have same2 := same1.trans (.plain plain2)
  -- The shard on a machine that works.
  have shard2 : sick ∨ ∃ sh : FvapiSpec.Store.Inode, k2.disk.live.binding above.id shard =
      some sh.id ∧ k2.disk.live.inode sh.id = some sh ∧ sh.kind = .directory ∧
        sh.device = above.device ∧ (∀ label, label = name ∨ Temporary label →
          k2.disk.live.binding sh.id label = none) ∧
        Adds (One above.id shard) k.disk.live k2.disk.live ∧
          (k.disk.live.binding above.id shard = some sh.id ∨ Unused k.disk.live sh.id) := by
    rcases told2 with sick' | ⟨bound, rfl⟩ | ⟨_, rfl⟩
    · exact .inl sick'
    · refine room.imp_right fun fits => ?_
      obtain ⟨inode, named⟩ := Option.isSome_iff_exists.mp bound
      obtain ⟨sh, live, kind, device, clear⟩ := fits inode named
      obtain rfl := (NativeKernel.inode_some live).2
      exact ⟨sh, named, live, kind, device, clear, .same rfl, .inl named⟩
    · have less := at1.whole.inodes above (NativeKernel.inode_some (under.live _ at1.holds)).1
      exact .inr ⟨⟨k.next, above.device, .directory, []⟩, made_new.1, made_new.2, rfl, rfl,
        fun label _ => made_empty at1.whole (Nat.ne_of_lt less) label, made_adds,
        .inr (next_unused at1.whole)⟩
  obtain ⟨d2, place2, file2, _⟩ := under.place at2 shardComponent shardOther
  rw [← isParent] at place2
  have rolePlain : Fvapi.Store.ModelIO.parentRole job ≠ "lock" := by
    unfold Fvapi.Store.ModelIO.parentRole
    split <;> decide
  refine open_keeps closed (.inl rfl) (under.below at2) shardComponent
    (.plain (by decide) rolePlain)
    (.inl (under.within at2)) (shard2.imp_right fun ⟨sh, named, live, kind, _⟩ => ⟨sh, named, live,
      by rw [kind]; decide, by rw [kind]; rfl⟩) at2 program2 (free.same same2).first
    (mode := .directory) (by
      show (if parent = "$parent" then _ else (Held.place m2 _).map _) = _
      rw [ite_eq_right up, place2, ← file2]
      rfl) ?_
  intro m3 id file sh binding live opens3 work3 program3 at3
  have same3 := same2.trans (.work work3)
  have kind : sh.kind = .directory := by
    simpa [modeOf, FvapiSpec.StoreNative.opens] using opens3
  have fits3 : sick ∨ sh.device = above.device ∧ (∀ label, label = name ∨ Temporary label →
      k2.disk.live.binding sh.id label = none) ∧
        Adds (One above.id shard) k.disk.live k2.disk.live ∧
          (k.disk.live.binding above.id shard = some sh.id ∨ Unused k.disk.live sh.id) := by
    refine shard2.imp_right fun ⟨sh', named', live', _, device', clear, adds⟩ => ?_
    rw [binding] at named'
    rw [← Option.some.inj named', live] at live'
    cases live'
    exact ⟨device', clear, adds⟩
  refine stat_keeps (kind := .directory) closed rfl
    (at3.node (List.mem_append_right _ List.mem_cons_self) live) (fits3.imp_right fun fits =>
      ⟨kind, fun facts same => .inr (.inr (by
      rw [same, fits.1]
      exact device.more (by show own _ ≠ ""; rw [ownParent]; exact some')))⟩) at3
    program3 (free.same same3).first ?_
  intro m4 facts _ device4 _ onside work4 program4 at4
  have same4 := same3.trans (.work work4)
  have sameDevice : sh.device = above.device := by
    rcases onside with root' | above' | onside
    · exact absurd (ownParent.symm.trans root') some'
    · exact absurd (ownParent.symm.trans above') up
    · exact device4.symm.trans (onside.same (device.more (by
        show own _ ≠ ""; rw [ownParent]; exact some')))
  refine inner_keeps program4 (fun _ _ _ _ h => by cases h) ⟨_, at4⟩ (fun _ _ broke => by
    unfold Fvapi.Store.ModelIO.action at broke
    simp only [purpose, parentPath'] at broke
    cases broke) fun m5 ran5 => ?_
  have ran5' : m5 = { m4 with
      activeJob := some job, currentTemp := none
      program := .getTemp parent job.role 8 :: .buildFile job :: rest } := by
    unfold Fvapi.Store.ModelIO.action at ran5
    simp only [purpose, parentPath'] at ran5
    exact (Except.ok.inj ran5).symm
  have core5 : core m5 = core m := by
    rw [ran5']
    show core m4 = core m
    exact same4.core
  have free5 : Free m5 := (free.same same4).core (by rw [ran5']; rfl) (by
    rw [ran5']; exact (free.same same4).drawing)
  -- From here on the shard is a part of what every step keeps.
  have closedJ : Kept (Inside I above sh shard) := kept_inside closed shardLasting
  have at5 : At (Inside I above sh shard) m5 _ _ :=
    ⟨at4.whole, ⟨at4.holds, binding, .inl kind, live⟩, by
      rw [ran5']; exact at4.table.keeps rfl rfl rfl rfl at4.table.buffers rfl rfl⟩
  have underJ : Owned found (Inside I above sh shard) (t ++ [⟨id, file, "shard",
      Fvapi.Store.ModelIO.parentRole job, own parent, sh.id, 0, some facts, false⟩]) parent
      ⟨id, file, "shard", Fvapi.Store.ModelIO.parentRole job, own parent, sh.id, 0, some facts,
        false⟩ sh :=
    { latest := by simp
      inode := rfl
      kind
      live := fun p holds => holds.2.2.2
      inner := fun p holds is =>
        tree p holds.1 above.id shard (holds.2.1.trans (congrArg some is))
      guard := by
        rw [sameDevice]
        exact (under.guard.wider fun _ holds => holds.1).one _
      there := fun p holds o inside => by
        rcases List.mem_append.mp inside with old | new
        · exact under.there p holds.1 o old
        · rw [List.mem_singleton.mp new, holds.2.2.2]
          rfl
      met := fun p holds => under.met p holds.1 }
  have deviceJ : Device (t ++ [⟨id, file, "shard", Fvapi.Store.ModelIO.parentRole job, own parent,
      sh.id, 0, some facts, false⟩]) sh.device := by
    rw [sameDevice]
    exact device.more (by show own _ ≠ ""; rw [ownParent]; exact some')
  refine stronger (J := Inside I above sh shard)
    (reached := fun m' k' => core m' = core m ∧ Free m' ∧
      m'.program = rest ∧ k'.honest = k.honest ∧
      (sick ∨ Told above.id shard name k.disk.live k'.disk.live) ∧
      At I m' k' t ∧ Placed honest above shard name job.bytes.data.toList k'.disk)
    (fun _ holds => holds.1) ?_
    fun m' k' ⟨core', free', program', honest', adds', at', placed⟩ =>
      next m' k' core' free' program' honest' adds' at' placed
  refine body_keeps closedJ underJ deviceJ plain' at5 free5 (by rw [ran5'])
    (untaped.imp_right fun not =>
      (core_of core5 (fun m => m.persistence.taped) fun _ => rfl).trans not)
    (fits3.imp_right fun fits label temporary => fits.2.1 label (.inr temporary)) (by rw [ran5']) ?_
  intro m6 k6 temp id' file' inode facts' temporary tempComponent core6 active6 free6
    honest6 adds6 program6 given6 mine6 at6 loaded6
  have tempOther : temp ≠ "$root" := by
    obtain ⟨x, rfl⟩ := temporary
    exact temporary_other
  have program6 : m6.program = .before (.syncFile "file") :: .before (.close "file") ::
      .before (.publish (Fvapi.Store.ModelIO.joined parent temp)
        (Fvapi.Store.ModelIO.joined parent name) job.role job.mode) ::
      ((if job.mode = .linkUnlink then Fvapi.Store.ModelIO.calls
          [.unlink (Fvapi.Store.ModelIO.joined parent temp) job.role] else []) ++
        (published.map .phase ++ (.before (.syncDirectory parent
          (Fvapi.Store.ModelIO.parentRole job)) :: .before (.close "shard") ::
            .fileDone :: rest))) := by
    rw [program6]
    unfold Fvapi.Store.ModelIO.publishFile Fvapi.Store.ModelIO.finishFile
    simp only [purpose, path, parentPath_joined component.2.2.2.1 component.1, some', ↓reduceIte,
      Fvapi.Store.ModelIO.calls, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
  have there6 := at6.node (List.mem_append_right _ List.mem_cons_self) loaded6.node
  refine sync_keeps closedJ (.inl ⟨"file", rfl⟩) there6 (.inl rfl)
    (.inl ((underJ.guard.one _).guarded at6)) at6 program6 free6.first (ask_slot at6) ?_
  intro m7 plain7 program7 at7
  have safe7 : k6.honest = true →
      Safe (synced k6 ⟨inode, sh.device, .regular, job.bytes.data.toList⟩).disk
        ⟨inode, sh.device, .regular, job.bytes.data.toList⟩ :=
    synced_safe at6.whole loaded6.node
  have live7 := synced_live k6 ⟨inode, sh.device, .regular, job.bytes.data.toList⟩
  have loaded7 := loaded6.same live7
  have same7 : Same m6 m7 := .plain plain7
  refine close_keeps rfl rfl (by
    rw [at7.node (List.mem_append_right _ List.mem_cons_self) loaded7.node]; rfl) at7 program7
    (free6.same same7).first ?_
  intro m8 work8 program8 at8
  have same8 := same7.trans (.buffers work8)
  refine publish_keeps closedJ underJ deviceJ temporary tempComponent tempOther component dollar
    lasting current at8 (free6.same same8) (fun h => honest6.trans (honest2.trans (is h)))
    (same8.job.trans active6) (loaded7.same rfl) given6 mine6 safe7 ?_ program8 ?_
  · rcases adds6 with sick' | adds6
    · exact .inl sick'
    refine fits3.imp_right fun fits => ?_
    show (synced k6 _).disk.live.binding _ _ = none
    rw [live7]
    exact adds6.free (fits.2.1 name (.inl rfl)) fun is => named_apart temporary lasting is.2
  intro m9 k9 inode9 same9 program9 honest9 at9 left9 told9 filed9
  have same9 := same8.trans same9
  have core9 : core m9 = core m := same9.core.trans (core6.trans core5)
  have honest9 : k9.honest = k.honest := honest9.trans (honest6.trans honest2)
  -- + the file under its name.
  let K : Disk → Prop := fun p => Inside I above sh shard p ∧
    Filed honest sh.id name sh.device job.bytes.data.toList inode9 p
  have closedK : Kept K := fun whole careful inside holds =>
    ⟨closedJ whole careful inside holds.1, kept_filed lasting whole careful inside holds.2⟩
  have underK : Owned found K _ parent _ sh := underJ.wider fun _ holds => holds.1
  have at9 : At K m9 k9 _ := ⟨at9.whole, ⟨at9.holds, filed9⟩, at9.table⟩
  -- The names, once the temporary one is gone.
  have total : ∀ {live : FvapiSpec.Store.Image}, live.binding above.id shard = some sh.id →
      live.binding sh.id temp = none → Adds (One sh.id temp) k9.disk.live live →
      sick ∨ Told above.id shard name k.disk.live live := by
    intro live named gone last
    rcases fits3 with sick' | fits
    · exact .inl sick'
    rcases adds6 with sick' | adds6
    · exact .inl sick'
    rcases told9 with sick' | ⟨adds9, _⟩
    · exact .inl sick'
    have adds9 : Adds (One sh.id name) k6.disk.live k9.disk.live := live7 ▸ adds9
    refine .inr ⟨(((fits.2.2.1.trans adds6).trans adds9).trans last).less ?_, fun inode is => by
      rw [named] at is
      cases is
      exact fits.2.2.2⟩
    rintro directory label (((one | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
    · exact .inr (.inl one)
    · exact .inl gone
    · exact .inr (.inr ⟨named, rfl⟩)
    · exact .inl gone
  refine stronger (J := K) (reached := fun m' k' => core m' = core m ∧ Free m' ∧
      m'.program = rest ∧ k'.honest = k.honest ∧
      (sick ∨ Told above.id shard name k.disk.live k'.disk.live) ∧
      At I m' k' t ∧ Placed honest above shard name job.bytes.data.toList k'.disk)
    (fun _ holds => holds.1) ?_ fun _ _ reached => .reach reached
  have tail : ∀ (m' : MachineOf Held) (k' : Kernel), core m' = core m → Free m' →
      k'.honest = k.honest →
      (sick ∨ Told above.id shard name k.disk.live k'.disk.live) →
      At K m' k' (t ++ [⟨id, file, "shard",
        Fvapi.Store.ModelIO.parentRole job, own parent, sh.id, 0, some facts, false⟩]) →
      m'.program = published.map .phase ++ (.before (.syncDirectory parent
          (Fvapi.Store.ModelIO.parentRole job)) :: .before (.close "shard") ::
            .fileDone :: rest) →
      Keeps hash sick (Mine found) (Good K) (fun m' k' => core m' = core m ∧ Free m' ∧
        m'.program = rest ∧ k'.honest = k.honest ∧
        (sick ∨ Told above.id shard name k.disk.live k'.disk.live) ∧
        At I m' k' t ∧ Placed honest above shard name job.bytes.data.toList k'.disk) m' k' := by
    intro m10 k10 core10 free10 honest10 adds10 at10 program10
    refine phases_keeps other at10 program10 ?_
    intro m11 plain11 program11 at11
    have same11 : Same m10 m11 := .plain plain11
    have there11 := at11.node (List.mem_append_right _ List.mem_cons_self) at11.holds.1.2.2.2
    refine sync_keeps closedK (.inr ⟨parent, _, rfl⟩) there11 (.inr kind)
      (.inl (underK.guard.guarded at11)) at11 program11 (free10.same same11).first ?_ ?_
    · obtain ⟨d, holder, seen⟩ := at11.table.holder underK.latest
      simp only [view, Open.view, Prod.mk.injEq] at seen
      show (Held.holder m11 parent).map _ = _
      rw [holder]
      exact congrArg (fun fd => some (Files.Call.sync fd)) seen.2.1
    intro m12 plain12 program12 at12
    have same12 := same11.trans (.plain plain12)
    refine close_keeps rfl rfl (by
      rw [at12.node (List.mem_append_right _ List.mem_cons_self) at12.holds.1.2.2.2]; rfl) at12
      program12 (free10.same same12).first ?_
    intro m13 work13 program13 at13
    have same13 := same12.trans (.buffers work13)
    refine step_keeps program13 (fun _ _ _ _ h => by cases h) ⟨_, at13⟩
      (m' := { m13 with program := rest, currentTemp := none, activeJob := none }) rfl ?_
    have core14 : core { m13 with program := rest, currentTemp := none, activeJob := none } =
        core m := by
      show core m13 = core m
      exact same13.core.trans core10
    refine .reach ⟨core14,
      (free10.same same13).core rfl (free10.same same13).drawing, rfl, honest10,
      ?_, ⟨at13.whole, at13.holds.1.1,
        at13.table.keeps rfl rfl rfl rfl at13.table.buffers rfl rfl⟩,
      sh, inode9, at13.holds.1.2.1, at13.holds.1.2.2.2, kind, sameDevice, ?_, fun h => ?_⟩
    · show sick ∨ Told _ _ _ _ (synced k10 sh).disk.live
      rw [synced_live]
      exact adds10
    · rw [← sameDevice]
      exact at13.holds.2
    · show Stays (synced k10 sh).disk sh.id name (· = inode9)
      unfold synced
      simp only [honest10.trans (is h), ↓reduceIte]
      exact barrier_name kind at11.holds.2.named
  split at program9
  · next links =>
    obtain ⟨d9, place9, file9, _⟩ := underK.place at9 tempComponent tempOther
    refine unlink_keeps closedK (underK.below at9) (underK.inner _ at9.holds) underK.guard temporary
      tempComponent (left9 links) (told9.imp_right fun told => by
        rw [told.2, ite_eq_right (by rw [links]; decide)]; rfl) at9 program9
      (free6.same same9).first ?_ ?_
    · show (Held.place m9 _).map _ = _
      rw [place9, ← file9]
      rfl
    · intro m10 k10 plain10 program10 honest10 _ gone10 at10
      have same10 : Same m9 m10 := .plain plain10
      refine tail m10 k10 (same10.core.trans core9) ((free6.same same9).same same10)
        (honest10.trans honest9) (total at10.holds.1.2.1 ?_ ?_) at10 program10
      · rw [gone10]; exact bound_gone
      · rw [gone10]; exact bound_adds
  · next links =>
    have mode : job.mode = .renameNoReplace := by
      cases is : job.mode with
      | renameNoReplace => rfl
      | linkUnlink => exact absurd is links
    refine tail m9 k9 core9 (free6.same same9) honest9 ?_ at9 program9
    rcases told9 with sick' | told
    · exact .inl sick'
    · exact total at9.holds.1.2.1 (by rw [told.2, ite_eq_left mode]) (.same rfl)

end Steps

end FvapiProof.Store.CrashJob
