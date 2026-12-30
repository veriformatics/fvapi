import FvapiProof.Store.CrashDraw
import FvapiProof.Store.CrashNames
import FvapiProof.Store.CrashWrite
import FvapiProof.Store.CrashPath

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.joined
  Fvapi.Store.ModelIO.closeFailed from Fvapi.Store.ModelIO
open private Fvapi.Store.Held.opened from Fvapi.Store.Held

/-! U4B, B5: a file's temporary name (contract `docs/contracts/U4B-native.md` § 4): drawn, then
made; one that is there already, an earlier try's own included, leads to another draw. -/
namespace FvapiProof.Store.CrashTemp

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Legal Inner after)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashDraw FvapiProof.Store.CrashWrite FvapiProof.Store.CrashPath
  FvapiProof.Store.CrashDisk

variable {found : FvapiSpec.Store.Image}

/-- The machine without what a file's whole job touches. -/
def core (m : MachineOf Held) : MachineOf Held :=
  { plain m with
    descriptions := [], nextDescription := 0, nextInode := 0, locked := none, lockCreated := false
    ids := [], cursors := [], temporaries := [], instances := [], entropyActive := none
    entropyPurpose := none, entropyOffset := 0, lastFact := none, lastEntropy := none
    activeJob := none, currentTemp := none, allocating := none, readBuffers := []
    persistence := { m.persistence with entries := [], drawn := .empty } }

section Core

variable {m m' : MachineOf Held}

theorem core_plain (same : plain m' = plain m) : core m' = core m := same_of same core fun _ => rfl

theorem core_work (same : work m' = work m) : core m' = core m := work_of same core fun _ => rfl

theorem core_still (same : CrashDraw.still m' = CrashDraw.still m) : core m' = core m :=
  still_of same core fun _ => rfl

theorem core_of {α : Type} (same : core m' = core m) (f : MachineOf Held → α)
    (reads : ∀ m, f (core m) = f m) : f m' = f m := by
  rw [← reads m', same, reads]

/-- A run under way: nothing has failed, no draw is open, none is collected. -/
structure Free (m : MachineOf Held) : Prop where
  first : m.primaryError = none
  drawing : m.entropyActive = none
  single : m.collectingEntropy = false

theorem Free.core (free : Free m) (same : core m' = CrashTemp.core m)
    (drawing : m'.entropyActive = none) : Free m' where
  first := (core_of same MachineOf.primaryError fun _ => rfl).trans free.first
  drawing
  single := (core_of same MachineOf.collectingEntropy fun _ => rfl).trans free.single

theorem Free.plain (free : Free m) (same : CrashTurn.plain m' = CrashTurn.plain m) : Free m' :=
  free.core (core_plain same)
    ((same_of same MachineOf.entropyActive fun _ => rfl).trans free.drawing)

theorem Free.work (free : Free m) (same : CrashMoves.work m' = CrashMoves.work m) : Free m' :=
  free.core (core_work same)
    ((work_of same MachineOf.entropyActive fun _ => rfl).trans free.drawing)

end Core

/-- The open folder of a path's file: a directory of the store on every disk that `I` allows. -/
structure Under (I : Disk → Prop) (t : List Open) (parent : String) (o : Open)
    (folder : FvapiSpec.Store.Inode) : Prop where
  latest : t.reverse.find? (·.path == own parent) = some o
  inode : o.inode = folder.id
  kind : folder.kind = .directory
  live : ∀ p, I p → p.live.inode folder.id = some folder
  inner : ∀ p, I p → folder.id ≠ p.parent

section Under

variable {I : Disk → Prop} {t : List Open} {parent name : String} {o : Open}
  {folder : FvapiSpec.Store.Inode} {m : MachineOf Held} {k : Kernel}

theorem Under.inside (under : Under I t parent o folder) : o ∈ t :=
  List.mem_reverse.mp (List.mem_of_find?_eq_some under.latest)

theorem Under.below (under : Under I t parent o folder) (at' : At I m k t) :
    k.folder o.file = some folder := by
  have live := under.live k.disk at'.holds
  simp [FvapiSpec.StoreNative.Kernel.folder, FvapiSpec.StoreNative.Kernel.node,
    at'.table.held o under.inside, under.inode, live, under.kind]

theorem Under.place (under : Under I t parent o folder) (at' : At I m k t)
    (component : Files.Component name) (other : name ≠ "$root") :
    ∃ d, Held.place m (Fvapi.Store.ModelIO.joined parent name) = some (d, name) ∧
      d.fd = o.file ∧ d.id = o.id := by
  obtain ⟨d, place, same⟩ := place_joined at'.table under.latest component other
  have := congrArg (fun v => (v.1, v.2.1)) same
  exact ⟨d, place, (Prod.mk.inj this).2, (Prod.mk.inj this).1⟩

end Under

/-- One below the store's lock: each call on it rests on the store's `Guard`; what is open already
is there, + what the process `found` as it started. -/
structure Owned (found : FvapiSpec.Store.Image) (I : Disk → Prop) (t : List Open) (parent : String)
    (o : Open) (folder : FvapiSpec.Store.Inode) : Prop extends Under I t parent o folder where
  guard : Guard I t folder.device
  there : ∀ p, I p → ∀ o ∈ t, (p.live.inode o.inode).isSome = true
  met : ∀ p, I p → ∀ id, (found.inode id).isSome = true → (p.live.inode id).isSome = true

theorem Owned.within {found : FvapiSpec.Store.Image} {I : Disk → Prop} {t : List Open}
    {parent : String} {o : Open}
    {folder : FvapiSpec.Store.Inode} {m : MachineOf Held} {k : Kernel}
    (owned : Owned found I t parent o folder) (at' : At I m k t) : Inner k o.file :=
  owned.guard.inner at' (owned.below at') (owned.inner k.disk at'.holds) rfl

theorem Under.wider {I J : Disk → Prop} {t : List Open} {parent : String} {o : Open}
    {folder : FvapiSpec.Store.Inode} (under : Under I t parent o folder)
    (wider : ∀ p, J p → I p) : Under J t parent o folder where
  latest := under.latest
  inode := under.inode
  kind := under.kind
  live := fun p holds => under.live p (wider p holds)
  inner := fun p holds => under.inner p (wider p holds)

theorem Owned.wider {found : FvapiSpec.Store.Image} {I J : Disk → Prop} {t : List Open}
    {parent : String} {o : Open}
    {folder : FvapiSpec.Store.Inode} (owned : Owned found I t parent o folder)
    (wider : ∀ p, J p → I p) : Owned found J t parent o folder where
  toUnder := owned.toUnder.wider wider
  guard := owned.guard.wider wider
  there := fun p holds => owned.there p (wider p holds)
  met := fun p holds => owned.met p (wider p holds)

section Create

variable {hash : Hash} {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {parent role name : String} {o : Open}
  {folder : FvapiSpec.Store.Inode} {m after' : MachineOf Held} {k k' : Kernel} {file value : Nat}

/-- A new file, the store's lock or one under a temporary name: open, empty, with no other name. -/
theorem create_opened (closed : Kept I) (under : Under I t parent o folder) (at' : At I m k t)
    {path slot : String} (apart : Apart t slot role) (current : name ≠ "CURRENT")
    (inside : k' ∈ after k (.createFile o.file name) (.opened file))
    (took : Held.take m (.create path slot role) (.opened file) = some (.ok (after', value))) :
    At I after' k'
      (t ++ [⟨m.nextDescription, file, slot, role, own path, k.next, 0, none, false⟩]) ∧
      Fresh k' folder.id name k.next folder.device [] ∧ k'.honest = k.honest ∧
      CrashNames.Adds (CrashNames.One folder.id name) k.disk.live k'.disk.live ∧
      work after' = work m ∧ after'.program = m.program := by
  have below := under.below at'
  have inner := under.inner k.disk at'.holds
  have careful : Careful k (.createFile o.file name) := ⟨current, fun other found => by
    rw [below] at found; cases found; exact inner⟩
  have kept := at'.kept closed careful inside
  obtain ⟨⟨machine, got⟩, opened', same⟩ := Option.map_eq_some_iff.mp took
  have is : after' = machine ∨ after' = { machine with lockCreated := true } := by
    simp only [Except.ok.injEq, Prod.mk.injEq] at same
    split at same
    · exact .inr same.1.symm
    · exact .inl same.1.symm
  have found : k.disk.live.binding folder.id name = none ∧ k.descriptor file = none ∧
      k' = { FvapiSpec.StoreNative.made k folder name .regular with
        held := k.held ++ [⟨file, k.next, 0⟩] } := by
    simp only [after, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
      Option.bind_some] at inside
    split at inside
    · next next' is =>
      split at is
      · cases is
      · next free =>
        cases is
        unfold FvapiSpec.StoreNative.opened at inside
        split at inside
        · cases inside
        · next closed' =>
          have unused : (FvapiSpec.StoreNative.made k folder name .regular).descriptor file =
              k.descriptor file := rfl
          rw [unused] at closed'
          exact ⟨by simpa using free, by simpa using closed', List.mem_singleton.mp inside⟩
    · cases inside
  obtain ⟨free, unused, rfl⟩ := found
  have table := at'.table.opens apart unused opened' (k' := { FvapiSpec.StoreNative.made k folder
    name .regular with held := k.held ++ [⟨file, k.next, 0⟩] }) rfl rfl
  refine ⟨⟨kept.1, kept.2, ?_⟩, ?_, rfl, CrashNames.made_adds, ?_⟩
  · rcases is with rfl | rfl
    · exact table
    · exact table.keeps rfl rfl rfl rfl table.buffers rfl rfl
  · have live : (FvapiSpec.StoreNative.made k folder name .regular).disk.live =
        FvapiSpec.Store.replaceBinding (FvapiSpec.Store.replaceInode k.disk.live
          ⟨k.next, folder.device, .regular, []⟩) folder.id name (some k.next) := by
      show (if folder.id = k.disk.parent then _ else _ : FvapiSpec.Store.Persistence).live = _
      rw [ite_eq_right inner]
      rfl
    have binding : ∀ directory other,
        (FvapiSpec.StoreNative.made k folder name .regular).disk.live.binding directory other =
          if directory = folder.id ∧ other = name then some k.next
          else k.disk.live.binding directory other := by
      intro directory other
      rw [live, binding_replace]
      rfl
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show (FvapiSpec.StoreNative.made k folder name .regular).disk.live.binding _ _ = _
      rw [binding, ite_eq_left ⟨rfl, rfl⟩]
    · intro directory other is
      have is : (FvapiSpec.StoreNative.made k folder name .regular).disk.live.binding directory
        other = some k.next := is
      rw [binding] at is
      split at is
      · next both => exact both.2
      · obtain ⟨b, inside', same⟩ := Option.map_eq_some_iff.mp is
        have := at'.whole.names b (List.mem_of_find?_eq_some inside')
        omega
    · show (FvapiSpec.StoreNative.made k folder name .regular).disk.live.inode _ = _
      rw [live]
      show (FvapiSpec.Store.replaceInode k.disk.live _).inode _ = _
      rw [inode_replace, ite_eq_left rfl]
    · intro window inside' here
      have files : (FvapiSpec.StoreNative.made k folder name .regular).disk.files =
          k.disk.files ++ [⟨k.next, none, [⟨k.next, folder.device, .regular, []⟩]⟩] := by
        show (if folder.id = k.disk.parent then _ else _ : FvapiSpec.Store.Persistence).files = _
        rw [ite_eq_right inner]
        rfl
      have inside' : window ∈ (FvapiSpec.StoreNative.made k folder name .regular).disk.files :=
        inside'
      rw [files] at inside'
      rcases List.mem_append.mp inside' with old | new
      · exact absurd here (Nat.ne_of_lt (at'.whole.files window old).1)
      · rw [List.mem_singleton.mp new]
  · unfold Fvapi.Store.Held.opened at opened'
    split at opened'
    · cases opened'
    · cases opened'
      rcases is with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- What follows a temporary file's making. -/
def Next (found : FvapiSpec.Store.Image) (hash : Hash) (sick : Prop) (I : Disk → Prop)
    (done : MachineOf Held → Kernel → Prop) (rest : List Instruction) (t : List Open)
    (parent role : String) (folder : FvapiSpec.Store.Inode) (base : MachineOf Held)
    (honest : Bool) (old : FvapiSpec.Store.Image) : Prop :=
  ∀ (m' : MachineOf Held) (k' : Kernel) (id file inode : Nat) (name : String),
    Temporary name → Files.Component name → core m' = core base → m'.activeJob = base.activeJob →
    Free m' → m'.currentTemp = some (Fvapi.Store.ModelIO.joined parent name) →
    m'.program = rest → k'.honest = honest → (∀ other ∈ t, other.inode ≠ inode) →
    found.inode inode = none →
    At I m' k' (t ++ [⟨id, file, "file", role, own (Fvapi.Store.ModelIO.joined parent name),
      inode, 0, none, false⟩]) →
    Fresh k' folder.id name inode folder.device [] →
    sick ∨ CrashNames.Adds (CrashNames.One folder.id name) old k'.disk.live →
    Keeps hash sick (Mine found) (Good I) done m' k'

/-- No temporary name is there. -/
def Swept (live : FvapiSpec.Store.Image) (folder : Nat) : Prop :=
  ∀ name, Temporary name → live.binding folder name = none

/-- Two turns in one: a name drawn, + the try to make it, up to eight of each. -/
theorem temp_both {sick : Prop} {base : MachineOf Held} {honest : Bool}
    {old : FvapiSpec.Store.Image} (closed : Kept I)
    (under : Owned found I t parent o folder) (plain' : role ≠ "lock")
    (untaped : sick ∨ base.persistence.taped = false)
    (next : Next found hash sick I done rest t parent role folder base honest old) :
    ∀ (left : Nat),
    (∀ (remaining : Nat) (m : MachineOf Held) (k : Kernel), remaining * 66 ≤ left →
      sick ∨ 0 < remaining ∧ Swept old folder.id ∧ k.disk.live = old → k.honest = honest →
      At I m k t → Free m → core m = core base → m.activeJob = base.activeJob →
      m.program = .getTemp parent role remaining :: rest →
      Keeps hash sick (Mine found) (Good I) done m k) ∧
    ∀ (remaining : Nat) (name : String) (m : MachineOf Held) (k : Kernel),
      remaining * 66 + 1 + (64 - m.retries) ≤ left →
      sick ∨ Swept old folder.id ∧ k.disk.live = old →
      k.honest = honest → At I m k t → Free m → core m = core base →
      m.activeJob = base.activeJob → Temporary name → Files.Component name → name ≠ "$root" →
      m.allocating = some ⟨parent, role, remaining, Fvapi.Store.ModelIO.joined parent name⟩ →
      m.program = .before (.create (Fvapi.Store.ModelIO.joined parent name) "file" role) ::
        .tempReady :: rest → Keeps hash sick (Mine found) (Good I) done m k := by
  intro left
  induction left using Nat.strongRecOn with
  | _ left ih =>
  constructor
  · intro remaining m k few swept honest' at' free same active head
    refine inner_keeps head (fun _ _ _ _ h => by cases h) ⟨t, at'⟩ ?_ fun m1 ran => ?_
    · intro _ e broke
      refine swept.elim (fun h => h) fun h => ?_
      unfold Fvapi.Store.ModelIO.action at broke
      dsimp only at broke
      rw [ite_eq_right (Nat.ne_of_gt h.1)] at broke
      cases broke
    have ran' : m1 = { m with
        lastEntropy := none
        program := .before (.random .temporaries) :: .tryTemp parent role remaining :: rest } ∧
          remaining ≠ 0 := by
      unfold Fvapi.Store.ModelIO.action at ran
      dsimp only at ran
      split at ran
      · cases ran
      · next some' => exact ⟨(Except.ok.inj ran).symm, some'⟩
    obtain ⟨ran', some'⟩ := ran'
    have still1 : CrashDraw.still m1 = CrashDraw.still m := by rw [ran']; rfl
    refine draw_keeps (at'.still still1)
      (untaped.imp_right fun not => by
        rw [ran']; exact (core_of same (fun m => m.persistence.taped) fun _ => rfl).trans not)
      (.inl (by rw [ran']; exact free.drawing)) (by rw [ran']) (by rw [ran']; exact free.first) ?_
    intro m2 fact same2 program2 at2 drawing2 _ told single
    obtain ⟨id, is⟩ := single fun _ => by rw [ran']; exact free.single
    obtain ⟨hex, entropy⟩ := told id is
    have still2 := same2.trans still1
    refine step_keeps program2 (fun _ _ _ _ h => by cases h) ⟨t, at2⟩ (m' := { m2 with
        allocating := some ⟨parent, role, remaining - 1,
          Fvapi.Store.ModelIO.joined parent (".fvapi-tmp-" ++ id)⟩
        program := .before (.create (Fvapi.Store.ModelIO.joined parent (".fvapi-tmp-" ++ id))
          "file" role) :: .tempReady :: rest }) ?_ ?_
    · unfold Fvapi.Store.ModelIO.action
      dsimp only
      rw [entropy]
      rfl
    have core3 : core { m2 with
        allocating := some ⟨parent, role, remaining - 1,
          Fvapi.Store.ModelIO.joined parent (".fvapi-tmp-" ++ id)⟩
        program := .before (.create (Fvapi.Store.ModelIO.joined parent (".fvapi-tmp-" ++ id))
          "file" role) :: .tempReady :: rest } = core m := by
      show core m2 = core m
      exact core_still still2
    have fewer : (remaining - 1) * 66 + 1 + (64 - m2.retries) < left := by omega
    exact (ih _ fewer).2 (remaining - 1) (".fvapi-tmp-" ++ id) _ k (Nat.le_refl _)
      (swept.imp_right And.right) honest'
      ⟨at2.whole, at2.holds, at2.table.keeps rfl rfl rfl rfl at2.table.buffers rfl rfl⟩
      (free.core core3 drawing2) (core3.trans same)
      ((still_of still2 MachineOf.activeJob fun _ => rfl).trans active)
      temporary_name (temporary_component hex) temporary_other rfl rfl
  · intro remaining name m k few swept honest' at' free same active temporary component other
      allocating head
    have below := under.below at'
    have careful : Careful k (.createFile o.file name) :=
      ⟨temporary_plain temporary, fun other found => by
        rw [below] at found; cases found; exact under.inner k.disk at'.holds⟩
    obtain ⟨d, place, file', _⟩ := under.place at' component other
    have legal : Legal k (callOf (.createFile o.file name)) := ⟨by rw [below]; rfl, component⟩
    refine call_keeps (libc := .createFile o.file name) head rfl
      (fun m' same => ⟨_, at'.same same⟩) ?_ ⟨legal,
        .inr ⟨under.within at', under.guard.guarded at', temporary⟩, trivial, .inl careful⟩
      (.inr (CrashServed.legal_served legal rfl)) ?_
    · show Option.map _ (Held.place m _) = _
      rw [place, ← file']
      rfl
    intro m1 reply k' result id count role' same1 program1 tried1 inside well took
    have free1 := free.plain same1
    have core1 := (core_plain same1).trans same
    have active1 := (same_of same1 MachineOf.activeJob fun _ => rfl).trans active
    have allocating1 := (same_of same1 MachineOf.allocating fun _ => rfl).trans allocating
    cases reply with
    | opened file =>
      obtain ⟨result', is⟩ : ∃ after' value, result = .ok (after', value) := by
        obtain ⟨x, _, is⟩ := Option.map_eq_some_iff.mp took
        exact ⟨_, _, is.symm⟩
      obtain ⟨value, rfl⟩ := is
      obtain ⟨now, loaded, honest1, adds, work', program'⟩ :=
        create_opened closed under.toUnder (at'.same same1) (.plain (by decide) plain')
          (temporary_plain temporary) inside took
      have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role')
        (before := m1) (m := result') (value := value)
        (c := .create (Fvapi.Store.ModelIO.joined parent name) "file" role) trivial
      obtain ⟨i, hook, program2⟩ := settled.2
      refine hook_keeps hook program2 ⟨_, now.same settled.1⟩ fun m2 same2 program3 _ => ?_
      have same2 := same2.trans settled.1
      have work2 : work m2 = work m1 := (work_plain same2).trans work'
      have allocating2 := (work_of work2 MachineOf.allocating fun _ => rfl).trans allocating1
      refine step_keeps (i := .tempReady) (rest := rest)
        (program3.trans (program'.trans program1)) (fun _ _ _ _ h => by cases h)
        ⟨_, now.same same2⟩ (m' := { m2 with
          currentTemp := some (Fvapi.Store.ModelIO.joined parent name), allocating := none
          program := rest }) ?_ ?_
      · unfold Fvapi.Store.ModelIO.action
        dsimp only
        rw [allocating2]
        rfl
      have core3 : core { m2 with
          currentTemp := some (Fvapi.Store.ModelIO.joined parent name), allocating := none
          program := rest } = core m1 := by
        show core m2 = core m1
        exact core_work work2
      have at3 := now.same same2
      exact next _ k' _ _ _ name temporary component (core3.trans core1)
        ((work_of work2 MachineOf.activeJob fun _ => rfl).trans active1)
        (free1.core core3
          ((work_of work2 MachineOf.entropyActive fun _ => rfl).trans free1.drawing))
        rfl rfl (honest1.trans honest')
        (fun other inside' same => by
          obtain ⟨node, live⟩ := Option.isSome_iff_exists.mp (under.there _ at'.holds other inside')
          have less' := at'.whole.inodes node (NativeKernel.inode_some live).1
          rw [(NativeKernel.inode_some live).2] at less'
          omega)
        (Option.not_isSome_iff_eq_none.mp fun known => by
          obtain ⟨node, live⟩ := Option.isSome_iff_exists.mp (under.met _ at'.holds _ known)
          have less' := at'.whole.inodes node (NativeKernel.inode_some live).1
          rw [(NativeKernel.inode_some live).2] at less'
          exact Nat.lt_irrefl _ less')
        ⟨at3.whole, at3.holds, at3.table.keeps rfl rfl rfl rfl at3.table.buffers rfl rfl⟩ loaded
        (swept.imp_right fun (h : Swept old folder.id ∧ k.disk.live = old) => by
          rw [← h.2]; exact adds)
    | errno code =>
      -- A healthy refusal = the name is there already.
      have sick' : sick := well.elim (fun h => h) fun refused => swept.elim (fun h => h) fun h => by
        obtain ⟨_, node, there, bound⟩ := refused
        rw [below] at there
        cases there
        rw [h.2, h.1 name temporary] at bound
        cases bound
      cases code with
      | zero => cases took
      | succ code =>
      have : result = .error (.io (callName
          (.create (Fvapi.Store.ModelIO.joined parent name) "file" role)) (.errno (code + 1))
            none) := (Option.some.inj took).symm
      subst this
      have honest1 : k'.honest = honest := by
        rcases errno_same (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ _ h => by cases h) inside with rfl | changed
        · exact honest'
        · exact (renamed_honest changed).trans honest'
      have now : At I m1 k' t :=
        (at'.failed closed careful (fun _ h => by cases h) inside).same same1
      have failed := settle_failed (hash := hash) (id := id) (count := count) (role := role')
        (code := code + 1) (c := .create (Fvapi.Store.ModelIO.joined parent name) "file" role) rfl
        free1.first
      generalize @settle Held (Held.world hash) m1
        (.create (Fvapi.Store.ModelIO.joined parent name) "file" role) id count role' _ = s
        at failed ⊢
      cases failed with
      | ends is after' => exact ends_keeps sick' now is after'
      | again _ _ more is after' tried =>
        obtain ⟨i, hook, program'⟩ := after'
        refine hook_keeps hook program' ⟨_, now.same is⟩ fun m2 same2 program2 tried2 => ?_
        have same2 := same2.trans is
        have fewer : remaining * 66 + 1 + (64 - m2.retries) < left := by omega
        exact (ih _ fewer).2 remaining name m2 k' (Nat.le_refl _) (.inl sick') honest1
          (now.same same2) (free1.plain same2) ((core_plain same2).trans core1)
          ((same_of same2 MachineOf.activeJob fun _ => rfl).trans active1) temporary component
          other ((same_of same2 MachineOf.allocating fun _ => rfl).trans allocating1)
          (program2.trans (by rw [program1]))
      | existing is => cases is
      | taken is _ allocation _ same2 after' _ =>
        rw [allocating1] at allocation
        cases allocation
        obtain ⟨i, hook, program'⟩ := after'
        refine hook_keeps hook program' ⟨_, now.same same2⟩ fun m2 same3 program2 _ => ?_
        have same3 := same3.trans same2
        have fewer : remaining * 66 < left := by omega
        exact (ih _ fewer).1 remaining m2 k' (Nat.le_refl _) (.inl sick') honest1
          (now.same same3) (free1.plain same3) ((core_plain same3).trans core1)
          ((same_of same3 MachineOf.activeJob fun _ => rfl).trans active1)
          (program2.trans (by rw [program1]))
      | reused is => cases is
    | _ => cases took

/-- A file's temporary name, from the first draw to the open file. -/
theorem temp_keeps {sick : Prop} (closed : Kept I) (under : Owned found I t parent o folder)
    (plain' : role ≠ "lock") {remaining : Nat} (at' : At I m k t) (free : Free m)
    (untaped : sick ∨ m.persistence.taped = false)
    (swept : sick ∨ 0 < remaining ∧ Swept k.disk.live folder.id)
    (head : m.program = .getTemp parent role remaining :: rest)
    (next : Next found hash sick I done rest t parent role folder m k.honest k.disk.live) :
    Keeps hash sick (Mine found) (Good I) done m k :=
  (temp_both closed under plain' untaped next (remaining * 66)).1 remaining m k (Nat.le_refl _)
    (swept.imp_right fun h => ⟨h.1, h.2, rfl⟩) rfl at' free rfl rfl head

end Create

end FvapiProof.Store.CrashTemp
