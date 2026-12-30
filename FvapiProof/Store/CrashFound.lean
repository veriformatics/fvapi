import FvapiProof.Store.CrashUnborn
import FvapiProof.Store.CrashOpening

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.joined
  Fvapi.Store.ModelIO.closeFailed Fvapi.Store.ModelIO.randomPurpose from Fvapi.Store.ModelIO

/-! U4B, B5: what only an init does (contract `docs/contracts/U4B-native.md` § 4, O3): the store's
directory made, its lock's file made, CURRENT put under its name for the first time. -/
namespace FvapiProof.Store.CrashFound

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel moved barrier after renamed made bound Legal)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashWrite FvapiProof.Store.CrashPath FvapiProof.Store.CrashDisk
  FvapiProof.Store.CrashTemp FvapiProof.Store.CrashPublish FvapiProof.Store.CrashJob
  FvapiProof.Store.CrashStore FvapiProof.Store.CrashObjects FvapiProof.Store.CrashStands
  FvapiProof.Store.CrashReplace FvapiProof.Store.CrashUnborn FvapiProof.Store.CrashReach
  FvapiProof.Store.CrashShelf FvapiProof.Store.CrashOpening FvapiProof.Store.CrashNames

variable {found : FvapiSpec.Store.Image}

variable {hash : Hash} {sick : Prop} {rest : List Instruction} {t : List Open} {k : Kernel}

/-- A call that an init makes once + that an errno ends: the root's making, CURRENT's publication.
-/
inductive Once (m : MachineOf Held) : ModelIO.Call → Files.Call → Prop
  | root {path role name : String} {folder : Nat} :
      Once m (.mkdir path role true) (.makeDirectory folder name)
  | renamed {source target role temp final : String} {mode : NamespaceMode} {folder : Nat} :
      (∀ job published, m.activeJob = some job → job.purpose ≠ .immutable published) →
      Once m (.publish source target role mode) (.renameNew folder temp final)
  | linked {source target role temp final : String} {mode : NamespaceMode} {folder : Nat} :
      (∀ job published, m.activeJob = some job → job.purpose ≠ .immutable published) →
      Once m (.publish source target role mode) (.link folder temp final)

/-- Where its names allow it, a machine that works makes it + refuses it with no errno. -/
theorem once_goes {m : MachineOf Held} {c : ModelIO.Call} {libc : Files.Call} (once : Once m c libc)
    {k' : Kernel} (goes : renamed k (callOf libc) = some k') : Served k (callOf libc) ∧
      ∀ code, ¬ FvapiSpec.StoreNative.Healthy k (callOf libc) (.errno code) := by
  refine ⟨⟨.done, k', by cases once <;> exact Option.mem_toList.mpr goes, by
    cases once <;> trivial⟩, ?_⟩
  rintro code well
  cases once <;>
  · obtain ⟨_, folder, below, bound⟩ := well
    simp [callOf, renamed, below, bound] at goes

/-- What follows such a call, whatever a kernel answers: the disk before it or the one after it. -/
theorem once_answered {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} {I J : Disk → Prop}
    {done : MachineOf Held → Kernel → Prop} {c : ModelIO.Call} {libc : Files.Call}
    {m : MachineOf Held} (once : Once m c libc)
    (goes : sick ∨ ∃ k', renamed k (callOf libc) = some k') (at' : At I m k t)
    (still : J k.disk) (there : ∀ k', renamed k (callOf libc) = some k' → J k'.disk)
    (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), plain m' = plain m →
      m'.program = rest → renamed k (callOf libc) = some k' → At J m' k' t →
      Keeps hash sick ask (Good J) done m' k') {m1 : MachineOf Held} {reply : Files.Reply}
    {k' : Kernel} {result : Except RuntimeError (MachineOf Held × Nat)} {id count : Nat}
    {role' : String} (same : plain m1 = plain m) (program : m1.program = rest)
    (inside : k' ∈ after k (callOf libc) (replyOf reply))
    (well : sick ∨ FvapiSpec.StoreNative.Healthy k (callOf libc) (replyOf reply))
    (took : Held.take m1 c reply = some result) :
    Keeps hash sick ask (Good J) done (@settle Held (Held.world hash) m1 c id count role' result)
      k' := by
  have calm : Fvapi.Store.ModelIO.randomPurpose c = none := by cases once <;> rfl
  have straight : Straight c := by cases once <;> trivial
  have shut : ∀ m1 : MachineOf Held, Fvapi.Store.ModelIO.closeFailed m1 c = m1 := by
    intro m1; cases once <;> rfl
  have close : ∀ file, callOf libc ≠ .close file := by cases once <;> exact fun _ h => by cases h
  have sync : ∀ file, callOf libc ≠ .sync file := by cases once <;> exact fun _ h => by cases h
  have write : ∀ file bytes, callOf libc ≠ .write file bytes := by
    cases once <;> exact fun _ _ h => by cases h
  have answer : ∀ {k'}, k' ∈ after k (callOf libc) .done → renamed k (callOf libc) = some k' := by
    intro k' inside
    cases once <;> exact Option.mem_toList.mp inside
  have ways : ∀ {m1 : MachineOf Held} {reply : Files.Reply}
      {result : Except RuntimeError (MachineOf Held × Nat)}, Held.take m1 c reply = some result →
      (reply = .done ∧ result = .ok (m1, 0)) ∨ ∃ code, reply = .errno (code + 1) ∧
        result = .error (.io (callName c) (.errno (code + 1)) none) := by
    intro m1 reply result took
    cases reply with
    | done => cases once <;> exact .inl ⟨rfl, (Option.some.inj took).symm⟩
    | errno code =>
      cases code with
      | zero => cases once <;> cases took
      | succ code => cases once <;> exact .inr ⟨code, rfl, (Option.some.inj took).symm⟩
    | _ => cases once <;> cases took
  have whole := (NativeKernel.after_steps at'.whole inside).2
  rcases ways took with ⟨rfl, rfl⟩ | ⟨code, rfl, rfl⟩
  · have is := answer inside
    have held := renamed_held is
    have now : At J m1 k' t :=
      ⟨whole, there k' is, (same_table same at'.table).keeps rfl rfl rfl rfl
      (same_table same at'.table).buffers held.1 held.2⟩
    have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role')
      (before := m1) (m := m1) (value := 0) (c := c) straight
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    exact next m2 k' ((same2.trans settled.1).trans same)
      (program2.trans program) is (now.same (same2.trans settled.1))
  · have held := errno_held close inside
    have now : At J m1 k' t := by
      refine ⟨whole, ?_, (same_table same at'.table).keeps rfl rfl rfl rfl
        (same_table same at'.table).buffers held.1 held.2⟩
      rcases errno_same close sync write inside with rfl | is
      · exact still
      · exact there k' is
    have first1 : m1.primaryError = none :=
      (same_of same MachineOf.primaryError fun _ => rfl).trans first
    have active1 : m1.activeJob = m.activeJob := same_of same MachineOf.activeJob fun _ => rfl
    have failed := settle_failed (hash := hash) (id := id) (count := count) (role := role')
      (code := code + 1) (c := c) calm first1
    generalize @settle Held (Held.world hash) m1 c id count role' _ = s at failed ⊢
    cases failed with
    | ends is after' =>
      refine ends_keeps ?_ now (is.trans (by rw [shut])) after'
      rcases goes, well with ⟨ill | ⟨_, goes⟩, ill | well⟩
      · exact ill
      · exact ill
      · exact ill
      · exact absurd well ((once_goes once goes).2 _)
    | again _ twice => cases once <;> cases twice
    | existing is => cases once <;> cases is
    | taken is => cases once <;> cases is
    | reused is _ active purpose =>
      rw [active1] at active
      cases once with
      | root => cases is
      | renamed other => exact absurd purpose (other _ _ active)
      | linked other => exact absurd purpose (other _ _ active)

/-- Such a call inside a run. -/
theorem once_keeps {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} {J : Disk → Prop}
    {done : MachineOf Held → Kernel → Prop} {c : ModelIO.Call} {libc : Files.Call}
    {m : MachineOf Held} (once : Once m c libc)
    (goes : sick ∨ ∃ k', renamed k (callOf libc) = some k')
    (fine : Fine ask m.persistence.root.name k (callOf libc)) (at' : At J m k t)
    (there : ∀ k', renamed k (callOf libc) = some k' → J k'.disk)
    (head : m.program = .before c :: rest) (first : m.primaryError = none)
    (asks : Held.request m c = some libc)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), plain m' = plain m →
      m'.program = rest → renamed k (callOf libc) = some k' → At J m' k' t →
      Keeps hash sick ask (Good J) done m' k') : Keeps hash sick ask (Good J) done m k := by
  refine call_keeps (libc := libc) head (by cases once <;> rfl) (fun m' same => ⟨_, at'.same same⟩)
    asks fine (goes.imp_right fun ⟨_, goes⟩ => (once_goes once goes).1) ?_
  intro m1 reply k' result id count role' same program retries inside well took
  exact once_answered once goes at' at'.holds there first next same program inside well took

/-- The one that gives CURRENT its name. -/
theorem once_nears {I J : Disk → Prop} {done : MachineOf Held → Kernel → Prop} {c : ModelIO.Call}
    {libc : Files.Call} {m : MachineOf Held} (once : Once m c libc)
    (goes : sick ∨ ∃ k', renamed k (callOf libc) = some k')
    (names : FvapiSpec.StoreNative.selects (callOf libc) = true) (legal : Legal k (callOf libc))
    (proper : FvapiSpec.StoreNative.Proper m.persistence.root.name k (callOf libc))
    (asked : Mine found k (callOf libc)) (at' : At I m k t) (still : J k.disk)
    (there : ∀ k', renamed k (callOf libc) = some k' → J k'.disk)
    (head : m.program = .before c :: rest) (first : m.primaryError = none)
    (asks : Held.request m c = some libc)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), plain m' = plain m →
      m'.program = rest → renamed k (callOf libc) = some k' → At J m' k' t →
      Keeps hash sick (Mine found) (Good J) done m' k') :
    Nears (hash := hash) (sick := sick) (ask := Mine found) (Good I)
      (Keeps hash sick (Mine found) (Good J) done) m k := by
  refine call_nears (libc := libc) head (by cases once <;> rfl) (fun m' same => ⟨_, at'.same same⟩)
    asks names legal proper asked (goes.imp_right fun ⟨_, goes⟩ => (once_goes once goes).1) ?_
  intro m1 reply k' result id count role' same program retries inside well took
  exact once_answered once goes at' still there first next same program inside well took

/-- A barrier through an open directory, by the directory's path. -/
theorem asks_barrier {m : MachineOf Held} {o : Open} {path role : String} (table : Table m k t)
    (latest : t.reverse.find? (·.path == own path) = some o) :
    Held.request m (.syncDirectory path role) = some (.sync o.file) := by
  obtain ⟨d, holder, seen⟩ := table.holder latest
  simp only [CrashTable.view, Open.view, Prod.mk.injEq] at seen
  show (Held.holder m path).map _ = _
  rw [holder]
  exact congrArg (fun fd => some (Files.Call.sync fd)) seen.2.1

/-- The store's own directory, made by its name in its parent's. -/
theorem asks_making {live : FvapiSpec.Store.Image} {m : MachineOf Held} {o : Open}
    {parent : FvapiSpec.Store.Inode} (folder : Folder live t "$parent" o parent)
    (table : Table m k t) (component : Files.Component m.persistence.root.name) {role : String} :
    Held.request m (.mkdir "$root" role true) =
      some (.makeDirectory o.file m.persistence.root.name) := by
  obtain ⟨d, holder, seen⟩ := table.holder folder.latest
  have file : d.fd = o.file := (Prod.mk.inj (congrArg (fun v => (v.1, v.2.1)) seen)).2
  show (Held.place m "$root").map _ = _
  unfold Held.place
  simp only [↓reduceIte, component, not_true_eq_false, holder]
  rw [← file]
  rfl

section Steps

variable {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}

/-- The lock's file, made. -/
theorem latch_keeps (closed : Kept I) {root : FvapiSpec.Store.Inode} {top : Open}
    (under : Under I t "" top root) (own' : ∀ p, I p → p.root = root.id)
    (apart : ∀ o ∈ t, o.slot ≠ "lock") {m : MachineOf Held} {k : Kernel} (at' : At I m k t)
    (unlocked : k.locked = none) (first : m.primaryError = none) (idle : m.allocating = none)
    (new : sick ∨ k.disk.live.binding root.id "LOCK" = none)
    (head : m.program = .before (.create "LOCK" "lock" "lock") :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (id file inode : Nat), work m' = work m →
      m'.program = rest → k'.honest = k.honest → k'.locked = k.locked →
      Fresh k' root.id "LOCK" inode root.device [] →
      sick ∨ Adds (One root.id "LOCK") k.disk.live k'.disk.live →
      At I m' k' (t ++ [⟨id, file, "lock", "lock", own "LOCK", inode, 0, none, false⟩]) →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  obtain ⟨left, few⟩ : ∃ left, 64 - m.retries ≤ left := ⟨_, Nat.le_refl _⟩
  induction left using Nat.strongRecOn generalizing m k with
  | ind left ih =>
  have below := under.below at'
  have component : Files.Component "LOCK" := by decide
  have careful : Careful k (.createFile top.file "LOCK") := ⟨by decide, fun other found => by
    rw [below] at found; cases found; exact under.inner k.disk at'.holds⟩
  obtain ⟨d, place, file', _⟩ := under.place at' component (by decide)
  have legal : Legal k (.createFile top.file "LOCK") :=
    ⟨by rw [below]; rfl, component_iff.mpr component⟩
  refine call_keeps (libc := .createFile top.file "LOCK") head rfl
    (fun m' same => ⟨_, at'.same same⟩) ?_
    ⟨legal, .inl ⟨⟨root, below, (own' _ at'.holds).symm, under.inner _ at'.holds⟩, rfl,
      unlocked⟩, trivial, .inl careful⟩ (.inr (CrashServed.legal_served legal rfl)) ?_
  · show Option.map _ (Held.place m "LOCK") = _
    rw [show Held.place m "LOCK" = some (d, "LOCK") from place, ← file']
    rfl
  intro m1 reply k' result id count role' same1 program1 retries inside well took
  have first1 : m1.primaryError = none :=
    (same_of same1 MachineOf.primaryError fun _ => rfl).trans first
  have idle1 : m1.allocating = none :=
    (same_of same1 MachineOf.allocating fun _ => rfl).trans idle
  cases reply with
  | opened file =>
    obtain ⟨result', is⟩ : ∃ after' value, result = .ok (after', value) := by
      obtain ⟨x, _, is⟩ := Option.map_eq_some_iff.mp took
      exact ⟨_, _, is.symm⟩
    obtain ⟨value, rfl⟩ := is
    have locked : k'.locked = k.locked := by
      simp only [callOf, replyOf, after, renamed, below, Option.bind_eq_bind,
        Option.bind_some] at inside
      split at inside
      · next made' is =>
        split at is
        · cases is
        · cases is
          unfold FvapiSpec.StoreNative.opened at inside
          split at inside
          · cases inside
          · rw [List.mem_singleton.mp inside]; rfl
      · cases inside
    obtain ⟨now, fresh, honest1, adds, work', program'⟩ :=
      create_opened closed under (at'.same same1) ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => apart⟩
        (by decide) inside took
    have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role')
      (before := m1) (m := result') (value := value) (c := .create "LOCK" "lock" "lock") trivial
    obtain ⟨i, hook, program2⟩ := settled.2
    refine hook_keeps hook program2 ⟨_, now.same settled.1⟩ fun m2 same2 program3 _ => ?_
    have same2 := same2.trans settled.1
    exact next m2 k' _ _ _
      ((work_plain same2).trans (work'.trans (work_plain same1)))
      (program3.trans (program'.trans program1)) honest1 locked fresh (.inr adds) (now.same same2)
  | errno code =>
    cases code with
    | zero => cases took
    | succ code =>
    have : result = .error (.io (callName (.create "LOCK" "lock" "lock")) (.errno (code + 1))
        none) := (Option.some.inj took).symm
    subst this
    have honest1 : k'.honest = k.honest := by
      rcases errno_same (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) inside with rfl | changed
      · rfl
      · exact renamed_honest changed
    have locked := (errno_held (fun _ h => by cases h) inside).2
    have now : At I m1 k' t :=
      (at'.failed closed careful (fun _ h => by cases h) inside).same same1
    have failed := settle_failed (hash := hash) (id := id) (count := count) (role := role')
      (code := code + 1) (c := .create "LOCK" "lock" "lock") rfl first1
    generalize @settle Held (Held.world hash) m1 (.create "LOCK" "lock" "lock") id count role' _ = s
      at failed ⊢
    cases failed with
    | ends is after' =>
      refine ends_keeps ?_ now is after'
      rcases new, well with ⟨ill | free, ill | ⟨_, folder, found, bound⟩⟩
      · exact ill
      · exact ill
      · exact ill
      · rw [below] at found
        cases found
        rw [free] at bound
        cases bound
    | again four _ more is after' tried =>
      -- A machine that works does not break a call off.
      have ill : sick := well.elim (fun ill => ill) fun ⟨seventeen, _⟩ => by omega
      obtain ⟨i, hook, program'⟩ := after'
      refine hook_keeps hook program' ⟨_, now.same is⟩ fun m2 same2 program2 tried2 => ?_
      have same2 := same2.trans is
      have fewer : 64 - m2.retries < left := by omega
      refine ih _ fewer (now.same same2) (locked.trans unlocked)
        ((same_of same2 MachineOf.primaryError fun _ => rfl).trans first1)
        ((same_of same2 MachineOf.allocating fun _ => rfl).trans idle1) (.inl ill)
        (program2.trans (by rw [program1])) ?_ (Nat.le_refl _)
      intro m3 k3 id3 file3 inode work3 program3 honest3 locked3 fresh3 _
      exact next m3 k3 id3 file3 inode
        (work3.trans (work_plain (same2.trans same1))) program3 (honest3.trans honest1)
        (locked3.trans locked) fresh3 (.inl ill)
    | existing is => cases is
    | taken is _ allocation =>
      rw [idle1] at allocation
      cases allocation
    | reused is => cases is
  | _ => cases took

/-- From an init's first call to its root: the trusted parent opened, the store's directory made,
opened + told apart. A name that is taken ends the run. -/
theorem found_keeps {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Quiet ask] (closed : Kept I)
    {parent : FvapiSpec.Store.Inode}
    (parentLive : k.disk.live.inode k.disk.parent = some parent) {m : MachineOf Held}
    {name : String} (makes : ∀ {k directory}, FvapiSpec.StoreNative.Beside k directory →
      ask k (.makeDirectory directory name))
    (is : m.persistence.root.name = name) (component : Files.Component name)
    (new : sick ∨ parent.kind = .directory ∧ k.disk.live.binding parent.id name = none)
    (at' : At I m k []) (first : m.primaryError = none)
    (made' : parent.id = k.disk.parent → parent ∈ k.disk.live.inodes →
      k.disk.live.binding parent.id name = none → I (made k parent name .directory).disk)
    (head : m.program = .before (.openDirectory "$parent" "parent" "root_parent") ::
      .before (.stat "parent" .directory) :: .before (.mkdir "$root" "root" true) ::
      .phase "init.root_created" :: .before (.openDirectory "$root" "root" "root") ::
      .before (.stat "root" .directory) :: rest)
    (next : k.disk.live.binding parent.id name = none →
      ∀ (m' : MachineOf Held) (k' : Kernel) (o top : Open)
      (root : FvapiSpec.Store.Inode), root.kind = .directory →
      (∀ label, k'.disk.live.binding root.id label = none) →
      Founded k.disk.parent name root k'.disk → Folder k'.disk.live [o, top] "$parent" o parent →
      Shelf k'.disk.live root top [o, top] →
      (∀ name ∈ spaces, [o, top].reverse.find? (·.slot == name) = none) →
      (∀ x ∈ [o, top], x.slot ≠ "lock") →
      k'.honest = k.honest → k'.locked = none → work m' = work m → m'.program = rest →
      At I m' k' [o, top] → Keeps hash sick ask (Good I) done m' k') :
    Keeps hash sick ask (Good I) done m k := by
  have unlocked : k.locked = none := by
    rcases at'.table.lock with ⟨_, free, _⟩ | ⟨_, inside, _⟩
    · exact free
    · cases inside
  obtain ⟨inside, parentId⟩ := NativeKernel.inode_some parentLive
  refine parent_keeps closed parentLive at'.table.nothing (new.imp_right fun new => new.1) at' head
    first ?_
  intro m1 id1 file1 facts1 kind1 work1 program1 at1
  have first1 := (work_of work1 MachineOf.primaryError fun _ => rfl).trans first
  have root1 : m1.persistence.root.name = name :=
    (work_of work1 (fun m => m.persistence.root.name) fun _ => rfl).trans is
  let o1 : Open :=
    ⟨id1, file1, "parent", "root_parent", "$parent", parent.id, 0, some facts1, false⟩
  let k1 : Kernel := { k with held := k.held ++ [⟨file1, parent.id, 0⟩] }
  have folder1 : Folder k1.disk.live ([] ++ [o1]) "$parent" o1 parent :=
    ⟨by simp [o1, own], rfl, kind1, by rw [parentId]; exact parentLive⟩
  have below1 : k1.folder file1 = some parent := folder1.below at1
  have asks1 := asks_making (role := "root") folder1 at1.table (by rw [root1]; exact component)
  rw [root1] at asks1
  have made1 : ∀ {k'}, renamed k1 (callOf (.makeDirectory file1 name)) = some k' →
      k' = made k1 parent name .directory ∧ k.disk.live.binding parent.id name = none := by
    intro k' changed
    simp only [callOf, renamed, below1, Option.bind_eq_bind, Option.bind_some] at changed
    split at changed
    · cases changed
    · next free =>
      cases changed
      exact ⟨rfl, by simpa using free⟩
  have goes : sick ∨ ∃ k', renamed k1 (callOf (.makeDirectory file1 name)) = some k' :=
    new.imp_right fun ⟨_, free⟩ => ⟨made k1 parent name .directory, by
      have free : k1.disk.live.binding parent.id name = none := free
      simp [callOf, renamed, below1, free]⟩
  refine once_keeps .root goes ⟨⟨by rw [below1]; rfl, component_iff.mpr component⟩,
    .inl ⟨⟨parent, below1, parentId⟩, root1.symm, unlocked⟩, makes ⟨parent, below1, parentId⟩,
    .inr ⟨file1, by rw [root1]; rfl, parent, below1, parentId⟩⟩ at1
    (fun k' changed => ?_) program1 first1 asks1 ?_
  · obtain ⟨rfl, free⟩ := made1 changed
    exact made' parentId inside free
  intro m2 k2 plain2 program2 changed at2
  obtain ⟨rfl, free⟩ := made1 changed
  have founded : Founded k.disk.parent name ⟨k.next, parent.device, .directory, []⟩
      (made k1 parent name .directory).disk := made_founded (k := k1) at1.whole inside parentId
  refine phases_keeps (names := ["init.root_created"]) (by decide) at2 program2 ?_
  intro m3 plain3 program3 at3
  have work3 : work m3 = work m := (work_plain (plain3.trans plain2)).trans work1
  have first3 := (work_of work3 MachineOf.primaryError fun _ => rfl).trans first
  have root3 : m3.persistence.root.name = name :=
    (work_of work3 (fun m => m.persistence.root.name) fun _ => rfl).trans is
  have folder3 : Folder (made k1 parent name .directory).disk.live ([] ++ [o1]) "$parent" o1
      parent := ⟨folder1.latest, rfl, kind1, made_live at1.whole folder1.live⟩
  have asks3 := asks_store (slot := "root") (role := "root") folder3 at3.table
    (by rw [root3]; exact component)
  rw [root3] at asks3
  refine reach_keeps closed (.inl rfl) (folder3.below at3) (component_iff.mpr component)
    (mode := .directory) (.plain (by decide) (by decide)) (.inr ⟨⟨parent, folder3.below at3,
      parentId.trans (made_disk k1 parent name .directory).2.symm⟩, root3.symm⟩)
    (.inr ⟨_, by rw [parentId]; exact founded.named, founded.live, rfl, (fun h => by cases h), rfl,
      fun _ _ _ _ => .inl (by decide)⟩) at3 program3 first3 asks3 ?_
  intro m4 id4 file4 root facts4 named4 live4 rootKind device4 _ _ work4 program4 at4
  let top : Open := ⟨id4, file4, "root", "root", own "$root", root.id, 0, some facts4, false⟩
  have same : root = ⟨k.next, parent.device, .directory, []⟩ := by
    have named := founded.named
    rw [← parentId, named4] at named
    have id : root.id = k.next := Option.some.inj named
    rw [id] at live4
    exact Option.some.inj (live4.symm.trans founded.live)
  have shelf4 : Shelf (made k1 parent name .directory).disk.live root top [o1, top] := by
    refine ⟨⟨by simp [top, own], rfl, rootKind, live4⟩, ⟨top, facts4, by simp [top, own], rfl,
      device4⟩, fun name inside => .inl ?_⟩
    simp only [spaces, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl <;> rfl
  have apart : parent.id ≠ k.next := Nat.ne_of_lt (at1.whole.inodes _ inside)
  refine next free m4 _ o1 top root rootKind (fun label => ?_) (by rw [same]; exact founded) ?_
    shelf4 ?_ ?_ rfl unlocked (work4.trans work3) program4 at4
  · rw [same]
    exact made_empty (k := k1) at1.whole apart label
  · exact folder3.more (new := top) (by simp [top, own])
  · intro name inside
    simp only [spaces, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl <;> rfl
  · intro x inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact (by decide : "parent" ≠ "lock")
    · exact (by decide : "root" ≠ "lock")

end Steps

/-- A store with everything in its place but CURRENT. -/
structure Ready (honest : Prop) (name : String) (s : Site)
    (objects : ObjectKey → Fvapi.Store.Bytes → Prop) (p : Disk) : Prop where
  ground : Ground p
  unborn : Unborn name p
  frame : Frame honest s p
  bare : May p s.root.id "CURRENT" fun _ => False
  objects : ∀ key bytes, objects key bytes → Holds honest s.space key bytes p

section First

variable {done : MachineOf Held → Kernel → Prop} {honest : Prop} {name : String} {s : Site}
  {root beside : Open} {top : Space → Open} {bytes : Fvapi.Store.Bytes}
  {objects : ObjectKey → Fvapi.Store.Bytes → Prop} {generation : RecordRef .generation}
  {number : Nat} {mode : NamespaceMode}

theorem kept_ready (sound : s.Sound) (digests : ∀ key bytes, objects key bytes → Named key) :
    Kept (Ready honest name s objects) := by
  intro k next call answer whole careful inside ready
  exact ⟨kept_ground whole careful inside ready.ground,
    kept_unborn whole careful inside ready.unborn,
    kept_frame sound whole careful inside ready.frame, kept_current whole careful inside ready.bare,
    fun key bytes known => kept_holds (digests key bytes known) whole careful inside
      (ready.objects key bytes known)⟩

/-- CURRENT's job in an init: its file, its name for the first time, the root's barrier + the
parent's. Until the root's barrier a power loss may take the name away, after it the store stands.
-/
theorem first_keeps {I : Disk → Prop} (sound : s.Sound)
    (digests : ∀ key bytes, objects key bytes → Named key) (desk : Desk t s root top)
    (parent : t.reverse.find? (·.path == own "$parent") = some beside ∧ beside.inode = s.parent)
    (one : ∀ p, Ready honest name s objects p → I p)
    (young : ∀ inode p, Ground p → Young honest s ⟨inode, bytes.data.toList, objects⟩ p → I p)
    (new : ∀ inode p, Ground p → Stands honest s [⟨inode, bytes.data.toList, objects⟩] p → I p)
    {m : MachineOf Held} (at' : At (Ready honest name s objects) m k t) (free : Free m)
    (untaped : sick ∨ m.persistence.taped = false)
    (clear : sick ∨ Swept k.disk.live s.root.id ∧
      k.disk.live.binding s.root.id "CURRENT" = none) (is : honest → k.honest = true)
    (head : m.program = .file ⟨"CURRENT", bytes, "current_temp", mode,
      .current generation number true⟩ :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (inode : Nat),
      core m' = core (installed m) → Free m' → m'.program = rest → k'.honest = k.honest →
      At (fun p => Ground p ∧ Stands honest s [⟨inode, bytes.data.toList, objects⟩] p) m' k' t →
      Keeps hash sick (Mine s.found) (Good I) done m' k') :
    Keeps hash sick (Mine s.found) (Good (Ready honest name s objects))
      (Nears (hash := hash) (sick := sick) (ask := Mine s.found)
        (Good (Ready honest name s objects)) (Keeps hash sick (Mine s.found) (Good I) done)) m k :=
          by
  have closed : Kept (Ready honest name s objects) := kept_ready sound digests
  have under := desk.under (J := Ready honest name s objects) sound fun _ holds => holds.frame
  refine stronger (J := Ready honest name s objects) (reached := fun m' k' => ∃ temp inode,
    Temporary temp ∧ Files.Component temp ∧ core m' = core m ∧ m'.activeJob = some
      ⟨"CURRENT", bytes,
      "current_temp", mode, .current generation number true⟩ ∧ Free m' ∧ k'.honest = k.honest ∧
    At (Ready honest name s objects) m' k' t ∧
    Loaded k' s.root.id temp inode s.root.device bytes.data.toList ∧
    (sick ∨ k'.disk.live.binding s.root.id "CURRENT" = none) ∧
    (∀ other ∈ t, other.inode ≠ inode) ∧ s.found.inode inode = none ∧
    (k'.honest = true → Safe k'.disk ⟨inode, s.root.device, .regular, bytes.data.toList⟩) ∧
    m'.program = swapping mode generation number temp true ++ rest) (fun _ holds => holds) ?_ ?_
  · refine written_keeps closed under desk.device at' free untaped
      (clear.imp_right fun clear => clear.1) head ?_
    intro m1 k1 temp inode temporary component core1 active1 free1 honest1 names1 at1 loaded1 given1
      mine1 safe1 program1
    refine .reach ⟨temp, inode, temporary, component, core1, active1, free1, honest1, at1, loaded1,
      ?_, given1, mine1, safe1, program1⟩
    rcases clear, names1 with ⟨ill | clear, ill | names1⟩
    · exact .inl ill
    · exact .inl ill
    · exact .inl ill
    · exact .inr (names1.free clear.2 fun is => current_lasting (is.2 ▸ temporary))
  rintro m1 k1 ⟨temp, inode, temporary, component, core1, active1, free1, honest1, at1,
    loaded1, clear1, given1, mine1, safe1, program1⟩
  let c : Choice := ⟨inode, bytes.data.toList, objects⟩
  have sound' : c.Sound := digests
  have is1 : honest → k1.honest = true := fun h => honest1.trans (is h)
  let Y : Disk → Prop := fun p => Ground p ∧ Young honest s c p
  let Z : Disk → Prop := fun p => Ground p ∧ Stands honest s [c] p
  have closedY : Kept Y := kept_and kept_ground (kept_young sound sound')
  have closedZ : Kept Z := kept_and kept_ground (kept_stands sound fun other picked => by
    rw [List.mem_singleton.mp picked]; exact sound')
  have underY := desk.under (J := Y) sound fun _ holds => holds.2.frame
  have current : ¬ Temporary "CURRENT" := current_lasting
  have apart : temp ≠ "CURRENT" := fun same => current (same ▸ temporary)
  have other : temp ≠ "$root" := by
    obtain ⟨x, rfl⟩ := temporary
    exact temporary_other
  -- CURRENT's name.
  have below := under.below at1
  obtain ⟨d, place, file, id⟩ := under.place at1 component other
  obtain ⟨d', place', _, id'⟩ := under.place at1 (name := "CURRENT") (by decide) (by decide)
  obtain ⟨libc, whole, asks⟩ : ∃ libc,
      (mode = .renameNoReplace ∧ libc = Files.Call.renameNew root.file temp "CURRENT" ∨
        mode = .linkUnlink ∧ libc = Files.Call.link root.file temp "CURRENT") ∧
      Held.request m1 (.publish (Fvapi.Store.ModelIO.joined "" temp) "CURRENT" "current_temp"
        mode) = some libc := by
    have place' : Held.place m1 "CURRENT" = some (d', "CURRENT") := place'
    unfold Held.request
    simp only [place, place', id, id', ne_eq, not_true_eq_false, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, file]
    cases mode
    · exact ⟨_, .inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨_, .inr ⟨rfl, rfl⟩, rfl⟩
  have which := whole.imp And.right And.right
  have purpose : ∀ job published, m1.activeJob = some job →
      job.purpose ≠ .immutable published := by
    intro job published active same
    rw [active1] at active
    cases active
    cases same
  have once : Once m1 (.publish (Fvapi.Store.ModelIO.joined "" temp) "CURRENT" "current_temp"
      mode) libc := by
    rcases which with rfl | rfl
    · exact .renamed purpose
    · exact .linked purpose
  have legal : Legal k1 (callOf libc) := by
    rcases which with rfl | rfl <;>
      exact ⟨by rw [below]; rfl, component_iff.mpr component, current_component, apart⟩
  have born : ∀ k', renamed k1 (callOf libc) = some k' → Y k'.disk := by
    intro k' changed
    refine ⟨change_ground at1.whole (renamed_change changed) at1.holds.ground, ?_⟩
    have linked := Young.linked at1.holds.frame ⟨fun h => safe1 (is1 h), at1.holds.objects⟩ sound'
      at1.holds.bare loaded1.named loaded1.node
    rcases which with rfl | rfl <;>
    · simp only [callOf, renamed, below, Option.bind_eq_bind, Option.bind_some,
        loaded1.named] at changed
      split at changed
      · cases changed
      · cases changed
        first
          | exact linked.renamed sound' temporary
          | exact linked
  have finished : FvapiSpec.StoreNative.Finished k1 root.file temp := by
    intro folder' inode' found named
    rw [below] at found
    cases found
    rw [loaded1.named] at named
    cases named
    exact ⟨at1.table.unheld given1, fun honest' =>
      ⟨_, (safe1 honest').live, (safe1 honest').window⟩⟩
  have proper : FvapiSpec.StoreNative.Proper m1.persistence.root.name k1 (callOf libc) := by
    rcases which with rfl | rfl <;>
      exact ⟨under.within at1, under.guard.guarded at1, temporary, current, finished⟩
  have mine : Mine s.found k1 (callOf libc) := by
    rcases which with rfl | rfl <;>
      exact fun folder' inode' is' named => by
        rw [below] at is'
        cases is'
        rw [loaded1.named] at named
        cases named
        exact mine1
  have goes : sick ∨ ∃ k', renamed k1 (callOf libc) = some k' := clear1.imp_right fun clear => by
    rcases which with rfl | rfl <;>
      exact ⟨_, by
        simp only [callOf, renamed, below, Option.bind_eq_bind, Option.bind_some, loaded1.named,
          clear, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl⟩
  -- What is left under the temporary name where CURRENT is a link.
  have left : ∀ k', renamed k1 (callOf libc) = some k' → ∀ inode',
      k'.disk.live.binding s.root.id temp = some inode' → s.found.inode inode' = none := by
    intro k' changed inode' named
    rcases which with rfl | rfl
    · simp only [callOf, renamed, below, Option.bind_eq_bind, Option.bind_some,
        loaded1.named] at changed
      split at changed
      · cases changed
      · cases changed
        have named : (moved k1.disk s.root.id temp "CURRENT" inode).live.binding s.root.id temp =
          some inode' := named
        unfold moved at named
        rw [bound_live, binding_replace, ite_eq_left ⟨rfl, rfl⟩] at named
        cases named
    · simp only [callOf, renamed, below, Option.bind_eq_bind, Option.bind_some,
        loaded1.named] at changed
      split at changed
      · cases changed
      · cases changed
        have named : (bound k1.disk s.root.id "CURRENT" (some inode)).live.binding s.root.id temp =
          some inode' := named
        rw [bound_live, binding_replace, ite_eq_right (fun h => apart h.2), loaded1.named] at named
        cases named
        exact mine1
  have link : mode = .linkUnlink → ∀ k', renamed k1 (callOf libc) = some k' →
      k'.disk.live.binding s.root.id temp = some inode := by
    intro links k' changed
    rcases whole with ⟨other, _⟩ | ⟨_, rfl⟩
    · rw [links] at other
      cases other
    · simp only [callOf, renamed, below, Option.bind_eq_bind, Option.bind_some,
        loaded1.named] at changed
      split at changed
      · cases changed
      · cases changed
        show (bound k1.disk s.root.id "CURRENT" (some inode)).live.binding s.root.id temp = _
        rw [bound_live, binding_replace, ite_eq_right (fun h => apart h.2), loaded1.named]
  refine .reach (once_nears once goes (by
      rcases which with rfl | rfl <;> simp [callOf, FvapiSpec.StoreNative.selects]) legal proper
        mine
        at1
    (one _ at1.holds) (fun k' changed => young inode _ (born k' changed).1 (born k' changed).2)
    program1 free1.first asks ?_)
  intro m2 k2 plain2 program2 changed at2'
  have at2 : At Y m2 k2 t := ⟨at2'.whole, born k2 changed, at2'.table⟩
  have honest2 : k2.honest = k1.honest := renamed_honest changed
  have free2 := free1.plain plain2
  -- Its temporary name away, then the root's barrier.
  refine stronger (J := Y) (reached := fun m' k' => plain m' = plain m1 ∧ m'.program =
      .before (.syncDirectory "$parent" "root_parent") :: .initialize generation number ::
        .phase "init.root_durable" :: .phase "snapshot.installed" :: .fileDone :: rest ∧
      k'.honest = k1.honest ∧ At Z m' k' t) (fun p holds => young inode p holds.1 holds.2) ?_ ?_
  · have onward : ∀ (m3 : MachineOf Held) (k3 : Kernel), plain m3 = plain m1 →
        m3.program = .phase "init.current_published" ::
          .before (.syncDirectory "$root" "root") ::
          .before (.syncDirectory "$parent" "root_parent") :: .initialize generation number ::
          .phase "init.root_durable" :: .phase "snapshot.installed" :: .fileDone :: rest →
        k3.honest = k1.honest → At Y m3 k3 t → Keeps hash sick (Mine s.found) (Good Y) (fun m' k' =>
          plain m' = plain m1 ∧ m'.program =
            .before (.syncDirectory "$parent" "root_parent") :: .initialize generation number ::
              .phase "init.root_durable" :: .phase "snapshot.installed" :: .fileDone :: rest ∧
            k'.honest = k1.honest ∧ At Z m' k' t) m3 k3 := by
      intro m3 k3 plain3 program3 honest3 at3
      refine phases_keeps (names := ["init.current_published"]) (by decide) at3 program3 ?_
      intro m4 plain4 program4 at4
      refine sync_keeps closedY (.inr ⟨_, _, rfl⟩)
        (at4.node underY.inside (by rw [underY.inode]; exact at4.holds.2.frame.live))
        (.inr sound.root) (.inl (underY.guard.guarded at4)) at4 program4
        (free1.plain (plain4.trans plain3)).first (asks_barrier at4.table underY.latest) ?_
      intro m5 plain5 program5 at5
      exact .reach ⟨plain5.trans (plain4.trans plain3), program5, honest3, at5.whole,
        ⟨at5.holds.1, at5.holds.2.covered sound.root fun h => honest3.trans (is1 h)⟩, at5.table⟩
    by_cases links : mode = .linkUnlink
    · rw [ite_eq_left links] at program2
      obtain ⟨d, place, file, _⟩ := underY.place at2 component other
      refine unlink_keeps closedY (underY.below at2) (underY.inner k2.disk at2.holds) underY.guard
        temporary (component_iff.mpr component) (left _ changed)
        (.inr (by rw [link links _ changed]; rfl)) at2 program2 free2.first (by
          show (Held.place m2 _).map _ = _
          rw [place, ← file]
          rfl) ?_
      intro m3 k3 plain3 program3 honest3 _ _ at3
      exact onward m3 k3 (plain3.trans plain2) program3 (honest3.trans honest2) at3
    · rw [ite_eq_right links] at program2
      exact onward m2 k2 plain2 program2 honest2 at2
  rintro m3 k3 ⟨plain3, program3, honest3, at3⟩
  -- The parent's barrier.
  refine stronger (J := Z) (reached := fun m' k' => plain m' = plain m1 ∧ m'.program =
      .initialize generation number :: .phase "init.root_durable" ::
        .phase "snapshot.installed" :: .fileDone :: rest ∧
      k'.honest = k1.honest ∧ At Z m' k' t) (fun p holds => new inode p holds.1 holds.2) ?_ ?_
  · obtain ⟨node, id, kind, safe⟩ := at3.holds.1.above
    refine sync_keeps closedZ (.inr ⟨_, _, rfl⟩) (at3.node
        (List.mem_reverse.mp (List.mem_of_find?_eq_some parent.1)) (by
          rw [parent.2, ← at3.holds.2.frame.parent, ← id]; exact safe.live))
      (.inr kind) (.inl ((desk.guard (J := Z) fun _ holds => holds.2.frame.stead).guarded at3)) at3
      program3 (free1.plain plain3).first (asks_barrier at3.table parent.1) ?_
    intro m4 plain4 program4 at4
    exact .reach ⟨plain4.trans plain3, program4, honest3, at4⟩
  rintro m4 k4 ⟨plain4, program4, honest4, at4⟩
  refine installed_keeps (generation := generation) (number := number)
    ⟨at4.whole, new inode _ at4.holds.1 at4.holds.2, at4.table⟩ (free1.plain plain4) (.inr rfl)
    (by decide) program4 ?_
  intro m5 core5 free5 program5 at5
  refine next m5 k4 inode (core5.trans ?_) free5 program5 (honest4.trans honest1)
    ⟨at5.whole, at4.holds, at5.table⟩
  show { core m4 with installed := true } = { core m with installed := true }
  rw [core_plain plain4, core1]

end First

end FvapiProof.Store.CrashFound
