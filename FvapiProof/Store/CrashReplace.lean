import FvapiProof.Store.CrashStands

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.joined Fvapi.Store.ModelIO.calls
  Fvapi.Store.ModelIO.publishFile Fvapi.Store.ModelIO.emit from Fvapi.Store.ModelIO

/-! U4B, B5: CURRENT replaced (contract `docs/contracts/U4B-native.md` § 4, O3): the one call that
is not careful. From it to the root's barrier a power loss may leave the old file or the new one,
both whole; the barrier leaves the new one alone. -/
namespace FvapiProof.Store.CrashReplace

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel moved barrier after)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashWrite FvapiProof.Store.CrashPath FvapiProof.Store.CrashDisk
  FvapiProof.Store.CrashTemp FvapiProof.Store.CrashPublish FvapiProof.Store.CrashJob
  FvapiProof.Store.CrashStore FvapiProof.Store.CrashObjects FvapiProof.Store.CrashStands
  FvapiProof.Store.CrashNames

variable {found : FvapiSpec.Store.Image}

section Disks

variable {honest : Prop} {s : Site} {c : Choice} {picks : List Choice} {p : Disk} {temp : String}

/-- One file more that CURRENT may lead to. -/
theorem _root_.FvapiProof.Store.CrashStands.Stands.more (stands : Stands honest s picks p)
    (chosen : Chosen honest s c p) : Stands honest s (c :: picks) p where
  frame := stands.frame
  live := by
    obtain ⟨old, picked, is⟩ := stands.live
    exact ⟨old, List.mem_cons_of_mem _ picked, is⟩
  stays := fun h => (stands.stays h).wider fun _ ⟨old, picked, is⟩ =>
    ⟨old, List.mem_cons_of_mem _ picked, is⟩
  chosen := fun other picked => by
    rcases List.mem_cons.mp picked with rfl | picked
    · exact chosen
    · exact stands.chosen other picked

/-- The rename's effect: CURRENT leads to the new file, nothing else of the store's has moved. -/
theorem _root_.FvapiProof.Store.CrashStands.Stands.replaced (stands : Stands honest s picks p)
    (chosen : Chosen honest s c p) (named : ∀ other ∈ c :: picks, other.Sound)
    (temporary : Temporary temp) (source : p.live.binding s.root.id temp = some c.inode)
    (node : p.live.inode c.inode = some ⟨c.inode, s.root.device, .regular, c.bytes⟩) :
    Stands honest s (c :: picks) (moved p s.root.id temp "CURRENT" c.inode) ∧
      (moved p s.root.id temp "CURRENT" c.inode).live.binding s.root.id "CURRENT" =
        some c.inode := by
  have lasting : ∀ {name : String}, ¬ Temporary name → name ≠ temp :=
    fun lasting same => lasting (same ▸ temporary)
  have apart : "CURRENT" ≠ temp := lasting current_lasting
  have inner : s.root.id ≠ s.parent :=
    fun same => stands.frame.inner (same.trans stands.frame.parent.symm)
  have away : some c.inode ≠ some p.parent :=
    fun same => stands.frame.tree.apart _ _ (source.trans same)
  have here : (moved p s.root.id temp "CURRENT" c.inode).live.binding s.root.id "CURRENT" =
      some c.inode := by
    unfold moved
    rw [bound_live, binding_replace, ite_eq_right fun same : _ ∧ _ => apart same.2, bound_live,
      binding_replace, ite_eq_left ⟨rfl, rfl⟩]
  refine ⟨⟨?_, ⟨c, List.mem_cons_self, here, node⟩, fun h => ?_, fun other picked => ?_⟩, here⟩
  · exact Frame.bound (Frame.bound stands.frame inner (fun space => by cases space <;> decide)
      (by decide) (by decide) away) inner (fun space => lasting (space_lasting space))
      (lasting (plain_lasting (by decide))) (lasting (plain_lasting (by decide)))
      (fun same => by cases same)
  · exact bound_stays (bound_stays ((stands.more chosen).stays h)
      (.inr ⟨c.inode, rfl, c, List.mem_cons_self, rfl⟩)) (.inl fun same => apart same.2)
  · exact Chosen.bound (Chosen.bound ((stands.more chosen).chosen other picked)
      (named other picked) fun _ _ hex => hex_free hex (c := 'C') (by decide) (by decide))
      (named other picked) fun _ _ hex => hex_lasting hex temporary

/-- The root's barrier behind it: the new file alone is left. -/
theorem _root_.FvapiProof.Store.CrashStands.Stands.covered {k : Kernel}
    (stands : Stands honest s picks (synced k s.root).disk) (kind : s.root.kind = .directory)
    (picked : c ∈ picks) (is : honest → k.honest = true)
    (named : k.disk.live.binding s.root.id "CURRENT" = some c.inode)
    (node : k.disk.live.inode c.inode = some ⟨c.inode, s.root.device, .regular, c.bytes⟩) :
    Stands honest s [c] (synced k s.root).disk where
  frame := stands.frame
  live := ⟨c, List.mem_cons_self, by rw [synced_live]; exact named,
    by rw [synced_live]; exact node⟩
  stays := fun h => by
    show Stays (if k.honest then barrier k.disk s.root else k.disk) _ _ _
    rw [ite_eq_left (is h)]
    exact (barrier_name kind named).wider fun inode same => ⟨c, List.mem_cons_self, same.symm⟩
  chosen := fun other picked' => by
    rw [List.mem_singleton.mp picked']
    exact stands.chosen c picked

end Disks

section Steps

variable {hash : Hash} {sick : Prop} {rest : List Instruction} {t : List Open} {k : Kernel}

theorem current_component : FvapiSpec.StoreNative.Component "CURRENT" := by
  rw [component_iff]
  unfold Files.Component
  decide

/-- The rename itself, with everything a kernel may answer: the disk before it or the one after it.
-/
theorem replace_nears {I J : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
    {path name : String} {generation : RecordRef .generation} {number inode : Nat} {o : Open}
    {parent : FvapiSpec.Store.Inode} (owned : Owned found I t "" o parent)
    (own' : ∀ p, I p → p.root = parent.id) (temporary : Temporary name)
    (component : FvapiSpec.StoreNative.Component name) (other : name ≠ "CURRENT")
    (source : k.disk.live.binding parent.id name = some inode)
    (alone : k.disk.live.binding parent.id "CURRENT" ≠ some inode)
    (given : ∀ other ∈ t, other.inode ≠ inode) (mine : found.inode inode = none)
    (safe : k.honest = true → ∃ node, k.disk.live.inode inode = some node ∧
      ⟨inode, some node, []⟩ ∈ k.disk.files) {m : MachineOf Held} (at' : At I m k t)
    (wider : I k.disk → J k.disk) (there : J (moved k.disk parent.id name "CURRENT" inode))
    (head : m.program = .before (.replaceCurrent path generation number) :: rest)
    (first : m.primaryError = none)
    (asks : Held.request m (.replaceCurrent path generation number) =
      some (.replace o.file name "CURRENT"))
    (next : ∀ (m' : MachineOf Held), plain m' = plain m → m'.program = rest →
      At J m' { k with disk := moved k.disk parent.id name "CURRENT" inode } t →
      Keeps hash sick (Mine found) (Good J) done m'
        { k with disk := moved k.disk parent.id name "CURRENT" inode }) :
    Nears (hash := hash) (sick := sick) (ask := Swaps found) (Good I)
      (Keeps hash sick (Mine found) (Good J) done) m k := by
  have below := owned.below at'
  have finished : FvapiSpec.StoreNative.Finished k o.file name := by
    intro folder' inode' found named
    rw [below] at found
    cases found
    rw [source] at named
    cases named
    exact ⟨at'.table.unheld given, safe⟩
  have changed : FvapiSpec.StoreNative.renamed k (.replace o.file name "CURRENT") =
      some { k with disk := moved k.disk parent.id name "CURRENT" inode } := by
    simp only [FvapiSpec.StoreNative.renamed, below, source, Option.bind_eq_bind,
      Option.bind_some, ite_eq_right alone]
  refine call_nears (libc := .replace o.file name "CURRENT") head rfl
    (fun m' same => ⟨_, at'.same same⟩) asks (by simp [callOf, FvapiSpec.StoreNative.selects])
    ⟨by rw [below]; rfl, component, current_component, other⟩ ⟨⟨parent, below,
      (own' _ at'.holds).symm, owned.inner _ at'.holds⟩, owned.guard.guarded at', temporary, rfl,
      finished⟩ ⟨fun folder' inode' is named => by
        rw [below] at is
        cases is
        rw [source] at named
        cases named
        exact mine, _, _, _, rfl⟩
    (.inr ⟨.done, _, Option.mem_toList.mpr changed, trivial⟩) ?_
  intro m1 reply k' result id count role' same program retries inside well took
  have whole := (NativeKernel.after_steps at'.whole inside).2
  cases reply with
  | done =>
    cases took
    have is : FvapiSpec.StoreNative.renamed k (.replace o.file name "CURRENT") = some k' :=
      Option.mem_toList.mp inside
    rw [changed] at is
    cases is
    have now : At J m1 { k with disk := moved k.disk parent.id name "CURRENT" inode } t :=
      ⟨whole, there, (same_table same at'.table).keeps rfl rfl rfl rfl
        (same_table same at'.table).buffers rfl rfl⟩
    have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role')
      (before := m1) (m := m1) (value := 0) (c := .replaceCurrent path generation number) trivial
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    exact next m2 ((same2.trans settled.1).trans same)
      (program2.trans program) (now.same (same2.trans settled.1))
  | errno code =>
    cases code with
    | zero => cases took
    | succ code =>
    have : result = .error (.io (callName (.replaceCurrent path generation number))
        (.errno (code + 1)) none) := (Option.some.inj took).symm
    subst this
    have held := errno_held (fun _ h => by cases h) inside
    have now : At J m1 k' t := by
      refine ⟨whole, ?_, (same_table same at'.table).keeps rfl rfl rfl rfl
        (same_table same at'.table).buffers held.1 held.2⟩
      rcases errno_same (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        inside with rfl | is
      · exact wider at'.holds
      · have is : FvapiSpec.StoreNative.renamed k (.replace o.file name "CURRENT") = some k' := is
        rw [changed] at is
        cases is
        exact there
    have first1 : m1.primaryError = none :=
      (same_of same MachineOf.primaryError fun _ => rfl).trans first
    have failed := settle_failed (hash := hash) (id := id) (count := count) (role := role')
      (code := code + 1) (c := .replaceCurrent path generation number) rfl first1
    generalize @settle Held (Held.world hash) m1 (.replaceCurrent path generation number) id count
      role' _ = s at failed ⊢
    cases failed with
    | ends is after' => exact ends_keeps (well.elim (fun h => h) fun h => h.elim) now is after'
    | again _ once => cases once
    | existing is => cases is
    | taken is => cases is
    | reused is => cases is
  | _ => cases took

/-- The descriptors a store works through: its root's + its two spaces', the lock's; with its
parent's + that of `tmp` they are all. -/
structure Desk (t : List Open) (s : Site) (root : Open) (top : Space → Open) : Prop where
  root : t.reverse.find? (·.path == own "") = some root ∧ root.inode = s.root.id
  space : ∀ space, t.reverse.find? (·.path == own (spaceName space)) = some (top space) ∧
    (top space).inode = (s.space space).id
  device : Device t s.root.device
  latch : ∃ o ∈ t, o.latched = true ∧ o.inode = s.lock.id
  all : ∀ o ∈ t, o.inode = s.parent ∨ o.inode = s.root.id ∨ o.inode = s.lock.id ∨
    o.inode = s.tmp.id ∨ ∃ space, o.inode = (s.space space).id

section Desk

variable {honest : Prop} {s : Site} {root : Open} {top : Space → Open} {J : Disk → Prop}

/-- The store's nodes under their names, now. -/
structure _root_.FvapiProof.Store.CrashStands.Stead (s : Site) (p : Disk) : Prop where
  above : ∃ node, p.live.inode p.parent = some node
  parent : p.parent = s.parent
  root : p.root = s.root.id
  live : p.live.inode s.root.id = some s.root
  space : ∀ space, p.live.inode (s.space space).id = some (s.space space)
  tmp : p.live.inode s.tmp.id = some s.tmp
  lock : p.live.inode s.lock.id = some s.lock
  latch : p.live.binding s.root.id "LOCK" = some s.lock.id
  met : ∀ id, (s.found.inode id).isSome = true → (p.live.inode id).isSome = true

theorem _root_.FvapiProof.Store.CrashStands.Frame.stead {p : Disk} (frame : Frame honest s p) :
    Stead s p :=
  ⟨frame.tree.live, frame.parent, frame.root, frame.live, fun space => (frame.space space).live,
    frame.tmp.live, frame.lock.live, frame.lock.named, frame.met⟩

theorem Desk.guard (desk : Desk t s root top) (stead : ∀ p, J p → Stead s p) :
    Guard J t s.root.device := by
  obtain ⟨o, inside, flag, inode⟩ := desk.latch
  refine ⟨⟨o, inside, flag, fun p holds => ⟨?_, s.lock, ?_⟩⟩, fun p holds => ⟨s.root, ?_, rfl⟩⟩
  · rw [(stead p holds).root, inode]
    exact (stead p holds).latch
  · rw [inode]
    exact (stead p holds).lock
  · rw [(stead p holds).root]
    exact (stead p holds).live

theorem Desk.there (desk : Desk t s root top) (stead : ∀ p, J p → Stead s p) :
    ∀ p, J p → ∀ o ∈ t, (p.live.inode o.inode).isSome = true := by
  intro p holds o inside
  have stead := stead p holds
  rcases desk.all o inside with is | is | is | is | ⟨space, is⟩ <;> rw [is]
  · obtain ⟨node, live⟩ := stead.above
    rw [← stead.parent, live]
    rfl
  · rw [stead.live]; rfl
  · rw [stead.lock]; rfl
  · rw [stead.tmp]; rfl
  · rw [stead.space space]; rfl

theorem Desk.under (desk : Desk t s root top) (sound : s.Sound)
    (frame : ∀ p, J p → Frame honest s p) : Owned s.found J t "" root s.root where
  latest := desk.root.1
  inode := desk.root.2
  kind := sound.root
  live := fun p holds => (frame p holds).live
  inner := fun p holds => (frame p holds).inner
  guard := desk.guard fun p holds => (frame p holds).stead
  there := desk.there fun p holds => (frame p holds).stead
  met := fun p holds => (frame p holds).met

theorem Desk.spaces (desk : Desk t s root top) (sound : s.Sound)
    (frame : ∀ p, J p → Frame honest s p) (space : Space) :
    Owned s.found J t (spaceName space) (top space) (s.space space) where
  latest := (desk.space space).1
  inode := (desk.space space).2
  kind := (sound.space space).1
  live := fun p holds => ((frame p holds).space space).live
  inner := fun p holds is => (frame p holds).tree.apart _ _
    (((frame p holds).space space).named.trans (congrArg some is))
  guard := by
    rw [(sound.space space).2]
    exact desk.guard fun p holds => (frame p holds).stead
  there := desk.there fun p holds => (frame p holds).stead
  met := fun p holds => (frame p holds).met

end Desk

section Job

variable {top : Space → Open} {done : MachineOf Held → Kernel → Prop} {honest : Prop} {s : Site}
    {picks : List Choice}
  {root : Open} {bytes : Fvapi.Store.Bytes} {objects : ObjectKey → Fvapi.Store.Bytes → Prop}
  {generation : RecordRef .generation} {number : Nat} {mode : NamespaceMode}

theorem ask_root {I : Disk → Prop} {m : MachineOf Held} (at' : At I m k t)
    (latest : t.reverse.find? (·.path == own "") = some root) :
    Held.request m (.syncDirectory "$root" "root") = some (.sync root.file) := by
  obtain ⟨d, holder, seen⟩ := at'.table.holder (path := "$root") latest
  simp only [CrashTable.view, Open.view, Prod.mk.injEq] at seen
  show (Held.holder m "$root").map _ = _
  rw [holder]
  exact congrArg (fun fd => some (Files.Call.sync fd)) seen.2.1

/-- The machine once its root is installed. -/
def installed (m : MachineOf Held) : MachineOf Held := { m with installed := true }

/-- From the last barrier to the end of CURRENT's job: no call. -/
theorem installed_keeps {I : Disk → Prop} {m : MachineOf Held} (at' : At I m k t)
    (free : Free m) {first : Instruction} {name : String}
    (kind : first = .sealRoot ∨ first = .initialize generation number)
    (other : name ≠ "snapshot.installed") (head : m.program = first :: .phase name ::
      .phase "snapshot.installed" :: .fileDone :: rest)
    (next : ∀ (m' : MachineOf Held), core m' = core (installed m) → Free m' →
      m'.program = rest → At I m' k t → Keeps hash sick (Mine found) (Good I) done m' k) :
    Keeps hash sick (Mine found) (Good I) done m k := by
  refine step_keeps head (fun _ _ _ _ h => by rcases kind with rfl | rfl <;> cases h) ⟨t, at'⟩
    (m' := { m with program := .phase name :: .phase "snapshot.installed" :: .fileDone :: rest })
    (by rcases kind with rfl | rfl <;> rfl) ?_ (by rcases kind with rfl | rfl <;> simp)
  generalize is : ({ m with program := .phase name :: .phase "snapshot.installed" ::
    .fileDone :: rest } : MachineOf Held) = m1
  have at1 : At I m1 k t := ⟨at'.whole, at'.holds, by
    rw [← is]; exact at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩
  refine phases_keeps (names := [name]) (fun inside => other (List.mem_singleton.mp inside).symm)
    at1 (by rw [← is]; rfl) ?_
  intro m2 plain2 program2 at2
  refine inner_keeps program2 (fun _ _ _ _ h => by cases h) ⟨t, at2⟩ (fun unseen e broke => ?_)
    fun m3 ran3 => ?_
  · unfold Fvapi.Store.ModelIO.action at broke
    simp only [↓reduceIte] at broke
    rw [emit_unseen (by exact unseen)] at broke
    cases broke
  unfold Fvapi.Store.ModelIO.action at ran3
  simp only [↓reduceIte] at ran3
  have same3 := plain_emit ran3
  have here : plain m3 = plain (installed m2) := same3.1
  have plain3 : plain m3 = plain (installed m) := by
    rw [here]
    show { plain m2 with installed := true } = { plain m with installed := true }
    rw [plain2, ← is]
    rfl
  have at2' : At I (installed m2) k t := ⟨at2.whole, at2.holds,
    at2.table.keeps rfl rfl rfl rfl at2.table.buffers rfl rfl⟩
  have at3 : At I m3 k t := at2'.same here
  refine step_keeps same3.2.1 (fun _ _ _ _ h => by cases h) ⟨t, at3⟩
    (m' := { m3 with program := rest, currentTemp := none, activeJob := none }) rfl ?_
  generalize is4 : ({ m3 with program := rest, currentTemp := none, activeJob := none } :
    MachineOf Held) = m4
  have core4 : core m4 = core (installed m) := by
    rw [← is4]
    show core m3 = core (installed m)
    exact core_plain plain3
  refine next m4 core4 ?_ (by rw [← is4]) ⟨at3.whole, at3.holds, by
    rw [← is4]; exact at3.table.keeps rfl rfl rfl rfl at3.table.buffers rfl rfl⟩
  refine Free.core (m := installed m) ⟨free.first, free.drawing, free.single⟩ core4 ?_
  rw [← is4]
  exact (same_of plain3 MachineOf.entropyActive fun _ => rfl).trans free.drawing

/-- From the rename to the end of CURRENT's job. -/
theorem swap_nears {I : Disk → Prop} {c : Choice} {temp : String} (sound : s.Sound)
    (named : ∀ other ∈ c :: picks, other.Sound) (desk : Desk t s root top)
    (temporary : Temporary temp) (component : Files.Component temp)
    (both : ∀ p, Stands honest s (c :: picks) p → I p) (new : ∀ p, Stands honest s [c] p → I p)
    {m : MachineOf Held} (at' : At (Stands honest s picks) m k t)
    (chosen : Chosen honest s c k.disk) (free : Free m) (is : honest → k.honest = true)
    (loaded : Loaded k s.root.id temp c.inode s.root.device c.bytes)
    (given : ∀ other ∈ t, other.inode ≠ c.inode) (mine : s.found.inode c.inode = none)
    (safe : k.honest = true → Safe k.disk ⟨c.inode, s.root.device, .regular, c.bytes⟩)
    (head : m.program = .before (.replaceCurrent (Fvapi.Store.ModelIO.joined "" temp) generation
      number) :: .phase "current.replaced" :: .before (.syncDirectory "$root" "root") ::
        .sealRoot :: .phase "root.synced" :: .phase "snapshot.installed" :: .fileDone :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), core m' = core (installed m) →
      Free m' → m'.program = rest → k'.honest = k.honest → At (Stands honest s [c]) m' k' t →
      Keeps hash sick (Mine s.found) (Good I) done m' k') :
    Nears (hash := hash) (sick := sick) (ask := Swaps s.found) (Good (Stands honest s picks))
      (Keeps hash sick (Mine s.found) (Good I) done) m k := by
  have other : temp ≠ "CURRENT" := fun same => current_lasting (same ▸ temporary)
  have owned := desk.under (J := Stands honest s picks) sound fun _ holds => holds.frame
  have under := desk.under (J := Stands honest s (c :: picks)) sound fun _ holds => holds.frame
  obtain ⟨there, here⟩ := at'.holds.replaced chosen named temporary loaded.named loaded.node
  refine replace_nears owned (fun _ holds => holds.frame.root) temporary
    (component_iff.mpr component) other loaded.named (fun is => other (loaded.alone _ _ is).symm)
    given mine (fun honest' => ⟨_, (safe honest').live, (safe honest').window⟩) at'
    (fun holds => both _ (holds.more chosen)) (both _ there) head free.first ?_ ?_
  · obtain ⟨d, place, file, id⟩ := owned.place at' component (by
      obtain ⟨x, rfl⟩ := temporary
      exact temporary_other)
    obtain ⟨r, holder, seen⟩ := at'.table.holder (path := "$root") under.latest
    simp only [CrashTable.view, Open.view, Prod.mk.injEq] at seen
    simp [Held.request, place, holder, id, seen.1, file]
  intro m1 plain1 program1 at3
  refine stronger (J := Stands honest s (c :: picks)) (reached := fun m' k' => plain m' = plain m ∧
    m'.program = .sealRoot :: .phase "root.synced" :: .phase "snapshot.installed" :: .fileDone ::
      rest ∧ k'.honest = k.honest ∧ At (Stands honest s [c]) m' k' t) both ?_ ?_
  · refine phases_keeps (names := ["current.replaced"]) (by decide)
      ⟨at3.whole, there, at3.table⟩ program1 ?_
    intro m2 plain2 program2 at4
    refine sync_keeps (kept_stands sound named) (.inr ⟨_, _, rfl⟩)
      (at4.node under.inside (by rw [under.inode]; exact at4.holds.frame.live)) (.inr sound.root)
      (.inl (under.guard.guarded at4)) at4 program2 (free.plain (plain2.trans plain1)).first
      (ask_root at4 under.latest) ?_
    intro m3 plain3 program3 at5
    exact .reach ⟨plain3.trans (plain2.trans plain1), program3, rfl, at5.whole,
      at5.holds.covered sound.root List.mem_cons_self is here loaded.node, at5.table⟩
  · rintro m1 k1 ⟨plain1, program1, honest1, at1⟩
    refine installed_keeps (generation := generation) (number := number)
      ⟨at1.whole, new _ at1.holds, at1.table⟩ (free.plain plain1) (.inl rfl) (by decide) program1 ?_
    intro m2 core2 free2 program2 at2
    refine next m2 k1 (core2.trans ?_) free2 program2 honest1
      ⟨at2.whole, at1.holds, at2.table⟩
    show { core m1 with installed := true } = { core m with installed := true }
    rw [core_plain plain1]

/-- What follows CURRENT's file once it is written, synced + closed under a temporary name. -/
def swapping (mode : NamespaceMode) (generation : RecordRef .generation) (number : Nat)
    (temp : String) : Bool → List Instruction
  | false => [.before (.replaceCurrent (Fvapi.Store.ModelIO.joined "" temp) generation number),
      .phase "current.replaced", .before (.syncDirectory "$root" "root"), .sealRoot,
      .phase "root.synced", .phase "snapshot.installed", .fileDone]
  | true => .before (.publish (Fvapi.Store.ModelIO.joined "" temp) "CURRENT" "current_temp" mode) ::
      ((if mode = .linkUnlink then
          [.before (.unlink (Fvapi.Store.ModelIO.joined "" temp) "current_temp")] else []) ++
        [.phase "init.current_published", .before (.syncDirectory "$root" "root"),
          .before (.syncDirectory "$parent" "root_parent"), .initialize generation number,
          .phase "init.root_durable", .phase "snapshot.installed", .fileDone])

/-- CURRENT's file, made, written, synced + closed under a temporary name. -/
theorem written_keeps {J : Disk → Prop} (closed : Kept J) {folder : FvapiSpec.Store.Inode}
    (under : Owned found J t "" root folder) (device : Device t folder.device) {initial : Bool}
    {m : MachineOf Held} (at' : At J m k t) (free : Free m)
    (untaped : sick ∨ m.persistence.taped = false) (swept : sick ∨ Swept k.disk.live folder.id)
    (head : m.program = .file ⟨"CURRENT", bytes, "current_temp", mode,
      .current generation number initial⟩ :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (temp : String) (inode : Nat),
      Temporary temp → Files.Component temp → core m' = core m →
      m'.activeJob = some ⟨"CURRENT", bytes, "current_temp", mode,
        .current generation number initial⟩ → Free m' → k'.honest = k.honest →
      sick ∨ Adds (One folder.id temp) k.disk.live k'.disk.live → At J m' k' t →
      Loaded k' folder.id temp inode folder.device bytes.data.toList →
      (∀ other ∈ t, other.inode ≠ inode) → found.inode inode = none →
      (k'.honest = true → Safe k'.disk ⟨inode, folder.device, .regular, bytes.data.toList⟩) →
      m'.program = swapping mode generation number temp initial ++ rest →
      Keeps hash sick (Mine found) (Good J) done m' k') :
    Keeps hash sick (Mine found) (Good J) done m k := by
  have noParent : parentPath "CURRENT" = "" :=
    parentPath_joined (parent := "") (name := "CURRENT") (by decide) (by decide)
  let job : FileJob := ⟨"CURRENT", bytes, "current_temp", mode,
    .current generation number initial⟩
  refine step_keeps head (fun _ _ _ _ h => by cases h) ⟨t, at'⟩
    (m' := { m with program := .fileBody job :: rest }) (by
      unfold Fvapi.Store.ModelIO.action
      simp only [noParent, ↓reduceIte]
      rfl) ?_
  have at1 : At J { m with program := .fileBody job :: rest } k t := ⟨at'.whole, at'.holds,
    at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩
  refine step_keeps rfl (fun _ _ _ _ h => by cases h) ⟨t, at1⟩
    (m' := { m with
      activeJob := some job, currentTemp := none
      program := .getTemp "" "current_temp" 8 :: .buildFile job :: rest }) (by
      unfold Fvapi.Store.ModelIO.action
      simp only [job, noParent]
      rfl) ?_
  generalize is : ({ m with
    activeJob := some job, currentTemp := none
    program := .getTemp "" "current_temp" 8 :: .buildFile job :: rest } : MachineOf Held) = m2
  have core2 : core m2 = core m := by rw [← is]; rfl
  have free2 : Free m2 := free.core core2 (by rw [← is]; exact free.drawing)
  have at2 : At J m2 k t := ⟨at'.whole, at'.holds, by
    rw [← is]; exact at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩
  refine body_keeps closed under (job := job) device (show "current_temp" ≠ "lock" by decide) at2
    free2 (by rw [← is]) (by rw [← is]; exact untaped) swept (by rw [← is]) ?_
  intro m3 k3 temp id file inode facts temporary component core3 active3 free3 honest3 names3
    program3 given3 mine3 at3 loaded3
  have program3 : m3.program = .phase "current.written" :: .before (.syncFile "file") ::
      .phase "current.synced" :: .before (.close "file") :: .phase "current.closed" ::
      (swapping mode generation number temp initial ++ rest) := by
    rw [program3]
    cases initial with
    | false => rfl
    | true => cases mode <;> rfl
  refine phases_keeps (names := ["current.written"]) (by decide) at3 program3 ?_
  intro m4 plain4 program4 at4
  have same4 : Same m3 m4 := .plain plain4
  have there := at4.node (List.mem_append_right _ List.mem_cons_self) loaded3.node
  refine sync_keeps closed (.inl ⟨"file", rfl⟩) there (.inl rfl)
    (.inl ((under.guard.one _).guarded at4)) at4 program4 (free3.same same4).first (ask_slot at4) ?_
  intro m5 plain5 program5 at5
  have same5 := same4.trans (.plain plain5)
  have safe5 : k3.honest = true → Safe (synced k3 ⟨inode, folder.device, .regular,
      job.bytes.data.toList⟩).disk ⟨inode, folder.device, .regular, job.bytes.data.toList⟩ :=
    synced_safe at4.whole loaded3.node
  have live5 := synced_live k3 ⟨inode, folder.device, .regular, job.bytes.data.toList⟩
  have loaded5 := loaded3.same live5
  refine phases_keeps (names := ["current.synced"]) (by decide) at5 program5 ?_
  intro m6 plain6 program6 at6
  have same6 := same5.trans (.plain plain6)
  refine close_keeps rfl rfl (by
    rw [at6.node (List.mem_append_right _ List.mem_cons_self) loaded5.node]; rfl) at6 program6
    (free3.same same6).first ?_
  intro m7 work7 program7 at7
  have same7 := same6.trans (.buffers work7)
  refine phases_keeps (names := ["current.closed"]) (by decide) at7 program7 ?_
  intro m8 plain8 program8 at8
  have same8 := same7.trans (.plain plain8)
  exact next m8 _ temp inode temporary component
    (same8.core.trans (core3.trans core2)) (same8.job.trans active3) (free3.same same8) honest3
    (names3.imp_right fun adds => live5.symm ▸ adds) at8
    (loaded5.same rfl) given3 mine3 safe5 program8

/-- CURRENT's whole job: a new file made, written + synced under a temporary name, the rename, the
root's barrier. Until the rename the store has the old file, until the barrier either one, after it
the new one. -/
theorem current_keeps {I : Disk → Prop} (sound : s.Sound) (named : ∀ other ∈ picks, other.Sound)
    (digests : ∀ key bytes, objects key bytes → Named key) (desk : Desk t s root top)
    (both : ∀ inode p, Stands honest s (⟨inode, bytes.data.toList, objects⟩ :: picks) p → I p)
    (new : ∀ inode p, Stands honest s [⟨inode, bytes.data.toList, objects⟩] p → I p)
    (sick' : sick) {m : MachineOf Held} (at' : At (Stands honest s picks) m k t)
    (put : ∀ key bytes, objects key bytes → Holds honest s.space key bytes k.disk) (free : Free m)
    (is : honest → k.honest = true)
    (head : m.program = .file ⟨"CURRENT", bytes, "current_temp", mode,
      .current generation number false⟩ :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (inode : Nat),
      core m' = core (installed m) → Free m' → m'.program = rest → k'.honest = k.honest →
      At (Stands honest s [⟨inode, bytes.data.toList, objects⟩]) m' k' t →
      Keeps hash sick (Mine s.found) (Good I) done m' k') :
    Keeps hash sick (Mine s.found) (Good (Stands honest s picks))
      (Nears (hash := hash) (sick := sick) (ask := Swaps s.found) (Good (Stands honest s picks))
        (Keeps hash sick (Mine s.found) (Good I) done)) m k := by
  let J : Disk → Prop := fun p => Stands honest s picks p ∧
    ∀ key bytes, objects key bytes → Holds honest s.space key bytes p
  have closed : Kept J := by
    rintro k next call answer whole careful inside ⟨stands, holds⟩
    exact ⟨kept_stands sound named whole careful inside stands, fun key bytes known =>
      kept_holds (digests key bytes known) whole careful inside (holds key bytes known)⟩
  have under := desk.under (J := J) sound fun _ holds => holds.1.frame
  refine stronger (J := J) (reached := fun m' k' => ∃ temp inode, Temporary temp ∧
    Files.Component temp ∧ core m' = core m ∧ Free m' ∧ k'.honest = k.honest ∧ At J m' k' t ∧
    Loaded k' s.root.id temp inode s.root.device bytes.data.toList ∧
    (∀ other ∈ t, other.inode ≠ inode) ∧ s.found.inode inode = none ∧
    (k'.honest = true → Safe k'.disk ⟨inode, s.root.device, .regular, bytes.data.toList⟩) ∧
    m'.program = swapping mode generation number temp false ++ rest)
    (fun p holds => holds.1) ?_ ?_
  · refine written_keeps closed under desk.device ⟨at'.whole, ⟨at'.holds, put⟩, at'.table⟩ free
      (.inl sick') (.inl sick') head ?_
    intro m1 k1 temp inode temporary component core1 _ free1 honest1 _ at1 loaded1 given1 mine1
      safe1 program1
    exact .reach ⟨temp, inode, temporary, component, core1, free1, honest1, at1, loaded1, given1,
      mine1, safe1, program1⟩
  · rintro m1 k1 ⟨temp, inode, temporary, component, core1, free1, honest1, at1, loaded1,
      given1, mine1, safe1, program1⟩
    have named' : ∀ other ∈ (⟨inode, bytes.data.toList, objects⟩ : Choice) :: picks,
        other.Sound := by
      intro other picked
      rcases List.mem_cons.mp picked with rfl | picked
      · exact digests
      · exact named other picked
    have is1 : honest → k1.honest = true := fun h => honest1.trans (is h)
    refine .reach (swap_nears (c := ⟨inode, bytes.data.toList, objects⟩) sound named' desk temporary
      component (both inode) (new inode) ⟨at1.whole, at1.holds.1, at1.table⟩
      ⟨fun h => safe1 (is1 h), at1.holds.2⟩ free1 is1 loaded1 given1 mine1 safe1 program1 ?_)
    intro m2 k2 core2 free2 program2 honest2 at2
    refine next m2 k2 inode (core2.trans ?_) free2 program2 (honest2.trans honest1) at2
    show { core m1 with installed := true } = { core m with installed := true }
    rw [core1]

end Job

end Steps

end FvapiProof.Store.CrashReplace
