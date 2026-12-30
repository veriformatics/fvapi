import FvapiProof.Store.CrashRead
import FvapiProof.Store.CrashTemp

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.joined Fvapi.Store.ModelIO.calls
  Fvapi.Store.ModelIO.closeFailed from Fvapi.Store.ModelIO

/-! U4B, B5: a written file gets its lasting name, or the file that has it already is compared,
synced + taken (contract `docs/contracts/U4B-native.md` § 4). Either way the name leads to the job's
bytes, safe while no barrier has failed. -/
namespace FvapiProof.Store.CrashPublish

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Legal Proper Finished after)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashWrite FvapiProof.Store.CrashPath FvapiProof.Store.CrashDisk
  FvapiProof.Store.CrashRead FvapiProof.Store.CrashTemp

variable {found : FvapiSpec.Store.Image}

/-- What a step inside a file's job leaves: the job + its temporary name, the run's own state. -/
structure Same (m m' : MachineOf Held) : Prop where
  core : core m' = core m
  job : m'.activeJob = m.activeJob
  temp : m'.currentTemp = m.currentTemp
  drawing : m'.entropyActive = m.entropyActive

section Same

variable {m m' m1 : MachineOf Held}

theorem Same.trans (one : Same m m1) (two : Same m1 m') : Same m m' :=
  ⟨two.core.trans one.core, two.job.trans one.job, two.temp.trans one.temp,
    two.drawing.trans one.drawing⟩

theorem Same.work (same : CrashMoves.work m' = CrashMoves.work m) : Same m m' :=
  ⟨core_work same, work_of same MachineOf.activeJob fun _ => rfl,
    work_of same MachineOf.currentTemp fun _ => rfl,
    work_of same MachineOf.entropyActive fun _ => rfl⟩

theorem Same.plain (same : CrashTurn.plain m' = CrashTurn.plain m) : Same m m' :=
  .work (work_plain same)

theorem Same.buffers {buffers : List (Nat × Fvapi.Store.Bytes)}
    (same : CrashMoves.work { m' with readBuffers := buffers } = CrashMoves.work m) : Same m m' :=
  have s := Same.work same
  ⟨s.core, s.job, s.temp, s.drawing⟩

theorem _root_.FvapiProof.Store.CrashTemp.Free.same (free : Free m) (same : Same m m') : Free m' :=
  free.core same.core (same.drawing.trans free.drawing)

end Same

/-- A name leads to a file with these bytes, + they are safe as long as `honest` holds. -/
structure Filed (honest : Prop) (folder : Nat) (name : String) (device : Nat) (bytes : List UInt8)
    (inode : Nat) (p : Disk) : Prop where
  named : p.live.binding folder name = some inode
  node : p.live.inode inode = some ⟨inode, device, .regular, bytes⟩
  safe : honest → Safe p ⟨inode, device, .regular, bytes⟩

theorem kept_filed {honest : Prop} {folder device inode : Nat} {name : String}
    {bytes : List UInt8} (lasting : ¬ Temporary name) :
    Kept (Filed honest folder name device bytes inode) := by
  intro k next call answer whole careful inside filed
  have firm : Firm k.disk ⟨inode, device, .regular, bytes⟩ :=
    .inr ⟨folder, name, lasting, filed.named⟩
  exact ⟨kept_binding lasting whole careful inside filed.named,
    (kept_node whole careful inside ⟨firm, filed.node⟩).2,
    fun h => kept_safe whole careful inside (filed.safe h)⟩

section Steps

variable {hash : Hash} {sick : Prop} {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {m : MachineOf Held} {k : Kernel}

theorem _root_.FvapiProof.Store.CrashMoves.At.node (at' : At I m k t) {o : Open} (inside : o ∈ t)
    {node : FvapiSpec.Store.Inode} (live : k.disk.live.inode o.inode = some node) :
    k.node o.file = some node := by
  unfold Kernel.node
  rw [at'.table.held o inside]
  exact live

/-- A piece of a program that keeps more than the rest of it needs. -/
theorem stronger {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} {J : Disk → Prop}
    {reached : MachineOf Held → Kernel → Prop}
    (wider : ∀ p, J p → I p) (piece : Keeps hash sick ask (Good J) reached m k)
    (next : ∀ m' k', reached m' k' → Keeps hash sick ask (Good I) done m' k') :
    Keeps hash sick ask (Good I) done m k :=
  (piece.wider fun _ _ ⟨t, at'⟩ => ⟨t, at'.whole, wider _ at'.holds, at'.table⟩).then next

theorem ask_slot {s : List Open} {o : Open} (at' : At I m k (s ++ [o])) :
    Held.request m (.syncFile o.slot) = some (.sync o.file) := by
  obtain ⟨d, found, seen⟩ := at'.table.slot (slot := o.slot) (o := o) (by simp)
  simp only [view, Open.view, Prod.mk.injEq] at seen
  show ((description m o.slot).toOption.map fun found => Files.Call.sync found.fd) = _
  rw [found]
  exact congrArg (fun fd => some (Files.Call.sync fd)) seen.2.1

variable {parent final temp : String} {o : Open} {folder : FvapiSpec.Store.Inode} {honest : Prop}

/-- The file that has the name already, after an errno alone: the job's bytes, synced, or the run
ends. -/
theorem reuse_keeps (sick' : sick) (closed : Kept I) (under : Owned found I t parent o folder)
    (device : Device t folder.device) (component : Files.Component final)
    (dollar : '$' ∉ final.toList) (lasting : ¬ Temporary final) (at' : At I m k t) (free : Free m)
    (is : honest → k.honest = true) {job : FileJob} (active : m.activeJob = some job)
    (head : m.program = .before (.openRead (Fvapi.Store.ModelIO.joined parent final) "existing"
        "reused_orphan") :: .before (.stat "existing" .regular) :: .before (.read "existing") ::
      .equalBytes (Fvapi.Store.ModelIO.joined parent final) job.bytes ::
      .before (.syncFile "existing") :: .before (.close "existing") :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (inode : Nat), Same m m' →
      m'.program = rest → k'.honest = k.honest → k'.disk.live = k.disk.live → At I m' k' t →
      Filed honest folder.id final folder.device job.bytes.data.toList inode k'.disk →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  obtain ⟨some', root, above⟩ := joined_plain (parent := parent) dollar component.1
  have plainPath : own (Fvapi.Store.ModelIO.joined parent final) =
      Fvapi.Store.ModelIO.joined parent final := ite_eq_right root
  obtain ⟨d, place, file', _⟩ := under.place at' component (by
    rintro rfl; exact dollar (by decide))
  refine open_keeps closed (.inr rfl) (under.below at') component (.plain (by decide) (by decide))
    ⟨under.within at', under.guard.guarded at', lasting⟩ (.inl sick') at' head free.first
      (mode := .read) ?_ ?_
  · show (Held.place m _).map _ = _
    rw [place, ← file']
    rfl
  intro m1 id file node binding live _ work1 program1 at1
  have same1 := Same.work work1
  have there1 := at1.node (List.mem_append_right _ List.mem_cons_self) live
  refine stat_keeps closed rfl there1 (.inl sick') at1 program1 (free.same same1).first ?_
  intro m2 facts kind device2 sized onside work2 program2 at2
  have same2 := same1.trans (.work work2)
  have regular : node.kind = .regular := kind
  have sameDevice : node.device = folder.device := by
    rcases onside with root' | above' | onside
    · exact absurd (plainPath.symm.trans root') some'
    · exact absurd (plainPath.symm.trans above') above
    · exact device2.symm.trans (onside.same (device.more (by
        show own _ ≠ ""; rw [plainPath]; exact some')))
  refine compare_keeps sick' closed under.guard sameDevice regular
    (sized regular) there1 at2 plainPath
    (same2.job.trans active) (fun _ => by simp) program2 (free.same same2).first ?_
  intro m3 k3 position work3 program3 disk3 honest3 there3 at3 equal
  have same3 := same2.trans (.buffers work3)
  refine sync_keeps closed (.inl ⟨"existing", rfl⟩) there3 (.inl regular)
    (.inl ((under.guard.one _).guarded at3)) at3 program3
    (free.same same3).first (ask_slot at3) ?_
  intro m4 plain4 program4 at4
  have same4 := same3.trans (.plain plain4)
  have live4 : (synced k3 node).disk.live.inode node.id = some node := by
    rw [synced_live, disk3]; exact live
  have there4 := at4.node (List.mem_append_right _ List.mem_cons_self) live4
  refine close_keeps rfl rfl (by
    show ((synced k3 node).node file).isSome = true
    rw [show (synced k3 node).node file = some node from there4]
    rfl) at4 program4 (free.same same4).first ?_
  intro m5 work5 program5 at5
  have shape : node = ⟨node.id, folder.device, .regular, job.bytes.data.toList⟩ := by
    cases node
    simp only at regular sameDevice equal
    rw [regular, sameDevice, equal]
  refine next m5 _ node.id (same4.trans (.buffers work5)) program5 honest3
    (show (synced k3 node).disk.live = _ by rw [synced_live, disk3]) at5
    ⟨?_, ?_, fun h => ?_⟩
  · show (synced k3 node).disk.live.binding folder.id final = some node.id
    rw [synced_live, disk3]
    exact binding
  · show (synced k3 node).disk.live.inode node.id = _
    rw [live4, ← shape]
  · rw [← shape]
    show Safe (synced k3 node).disk node
    exact synced_safe at3.whole (by rw [disk3]; exact live) (honest3.trans (is h))

theorem named_apart (temporary : Temporary temp) (lasting : ¬ Temporary final) : final ≠ temp :=
  fun is => lasting (is ▸ temporary)

/-- A temporary file under its lasting name, or the one that has the name. -/
theorem publish_keeps (closed : Kept I) (under : Owned found I t parent o folder)
    (device : Device t folder.device) (temporary : Temporary temp)
    (tempComponent : Files.Component temp) (tempOther : temp ≠ "$root")
    (component : Files.Component final) (dollar : '$' ∉ final.toList)
    (lasting : ¬ Temporary final) (current : final ≠ "CURRENT") {mode : NamespaceMode}
    {role : String} (at' : At I m k t) (free : Free m) (is : honest → k.honest = true)
    {job : FileJob} (active : m.activeJob = some job) {inode : Nat}
    (loaded : Loaded k folder.id temp inode folder.device job.bytes.data.toList)
    (given : ∀ other ∈ t, other.inode ≠ inode) (mine : found.inode inode = none)
    (safe : k.honest = true → Safe k.disk ⟨inode, folder.device, .regular, job.bytes.data.toList⟩)
    (fresh : sick ∨ k.disk.live.binding folder.id final = none)
    (head : m.program = .before (.publish (Fvapi.Store.ModelIO.joined parent temp)
      (Fvapi.Store.ModelIO.joined parent final) role mode) :: rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (inode' : Nat), Same m m' →
      m'.program = rest → k'.honest = k.honest → At I m' k' t →
      (mode = .linkUnlink → ∀ inode, k'.disk.live.binding folder.id temp = some inode →
        found.inode inode = none) →
      sick ∨ CrashNames.Adds (CrashNames.One folder.id final) k.disk.live k'.disk.live ∧
        k'.disk.live.binding folder.id temp =
          (if mode = .renameNoReplace then none else some inode) →
      Filed honest folder.id final folder.device job.bytes.data.toList inode' k'.disk →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  have below := under.below at'
  have apart := named_apart temporary lasting
  obtain ⟨d, place, file, same⟩ := under.place at' tempComponent tempOther
  obtain ⟨d', place', _, same'⟩ := under.place at' component (by
    rintro rfl; exact dollar (by decide))
  obtain ⟨libc, which, asks⟩ : ∃ libc,
      (mode = .renameNoReplace ∧ libc = Files.Call.renameNew o.file temp final ∨
        mode = .linkUnlink ∧ libc = Files.Call.link o.file temp final) ∧
      Held.request m (.publish (Fvapi.Store.ModelIO.joined parent temp)
        (Fvapi.Store.ModelIO.joined parent final) role mode) = some libc := by
    unfold Held.request
    simp only [place, place', same, same', ne_eq, not_true_eq_false, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, file]
    cases mode
    · exact ⟨_, .inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨_, .inr ⟨rfl, rfl⟩, rfl⟩
  have careful : Careful k (callOf libc) := by
    rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨temporary, current, fun other found => by
        rw [below] at found; cases found; exact under.inner k.disk at'.holds⟩
  have legal : Legal k (callOf libc) := by
    rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨by rw [below]; rfl, tempComponent, component, fun h => apart h.symm⟩
  have goes : ∀ k', FvapiSpec.StoreNative.renamed k (callOf libc) = some k' →
      Filed honest folder.id final folder.device job.bytes.data.toList inode k'.disk := by
    intro k' changed
    rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [callOf, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
        Option.bind_some, loaded.named] at changed
      split at changed
      · cases changed
      · cases changed
        refine ⟨?_, loaded.node, fun h => bound_safe (bound_safe (safe (is h)))⟩
        show (FvapiSpec.StoreNative.moved k.disk folder.id temp final inode).live.binding _ _ = _
        unfold FvapiSpec.StoreNative.moved
        rw [bound_live, binding_replace, ite_eq_right (fun h => apart h.2), bound_live,
          binding_replace, ite_eq_left ⟨rfl, rfl⟩]
    · simp only [callOf, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
        Option.bind_some, loaded.named] at changed
      split at changed
      · cases changed
      · cases changed
        refine ⟨?_, loaded.node, fun h => bound_safe (safe (is h))⟩
        show (FvapiSpec.StoreNative.bound k.disk folder.id final (some inode)).live.binding _ _ = _
        rw [bound_live, binding_replace, ite_eq_left ⟨rfl, rfl⟩]
  -- What is left under the temporary name.
  have left : ∀ k', FvapiSpec.StoreNative.renamed k (callOf libc) = some k' →
      ∀ inode', k'.disk.live.binding folder.id temp = some inode' → found.inode inode' = none := by
    intro k' changed inode' named
    rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [callOf, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
        Option.bind_some, loaded.named] at changed
      split at changed
      · cases changed
      · cases changed
        have named : (FvapiSpec.StoreNative.moved k.disk folder.id temp final inode).live.binding
          folder.id temp = some inode' := named
        unfold FvapiSpec.StoreNative.moved at named
        rw [bound_live, binding_replace, ite_eq_left ⟨rfl, rfl⟩] at named
        cases named
    · simp only [callOf, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
        Option.bind_some, loaded.named] at changed
      split at changed
      · cases changed
      · cases changed
        have named : (FvapiSpec.StoreNative.bound k.disk folder.id final (some inode)).live.binding
          folder.id temp = some inode' := named
        rw [bound_live, binding_replace, ite_eq_right (fun h => apart h.2.symm), loaded.named]
          at named
        cases named
        exact mine
  -- The names after it.
  have names : ∀ k', FvapiSpec.StoreNative.renamed k (callOf libc) = some k' →
      CrashNames.Adds (CrashNames.One folder.id final) k.disk.live k'.disk.live ∧
        k'.disk.live.binding folder.id temp =
          (if mode = .renameNoReplace then none else some inode) := by
    intro k' changed
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [callOf, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
        Option.bind_some, loaded.named] at changed
      split at changed
      · cases changed
      · cases changed
        have gone : (FvapiSpec.StoreNative.moved k.disk folder.id temp final inode).live.binding
          folder.id temp = none := CrashNames.bound_gone
        exact ⟨(CrashNames.bound_adds.trans CrashNames.bound_adds).less fun directory label new =>
          new.symm.imp (fun is => by rw [is.1, is.2]; exact gone) fun is => is, gone⟩
    · simp only [callOf, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
        Option.bind_some, loaded.named] at changed
      split at changed
      · cases changed
      · cases changed
        refine ⟨CrashNames.bound_adds, ?_⟩
        show (FvapiSpec.StoreNative.bound k.disk folder.id final (some inode)).live.binding _ _ = _
        rw [bound_live, binding_replace, ite_eq_right (fun h => apart h.2.symm), loaded.named]
        rfl
  have noClose : ∀ file, callOf libc ≠ .close file := by
    rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> · intro _ h; cases h
  have finished : Finished k o.file temp := by
    intro folder' inode' found named
    rw [below] at found
    cases found
    rw [loaded.named] at named
    cases named
    exact ⟨at'.table.unheld given, fun honest => ⟨_, (safe honest).live, (safe honest).window⟩⟩
  have proper : Proper m.persistence.root.name k (callOf libc) := by
    rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨under.within at', under.guard.guarded at', temporary, lasting, finished⟩
  have served : sick ∨ Served k (callOf libc) := fresh.imp_right fun clear => by
    have moved : ∃ k', FvapiSpec.StoreNative.renamed k (callOf libc) = some k' := by
      rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp only [callOf, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
          Option.bind_some, loaded.named, clear, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] <;> exact ⟨_, rfl⟩
    obtain ⟨k', moved⟩ := moved
    refine ⟨.done, k', ?_, ?_⟩ <;> rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Option.mem_toList.mpr moved
    · exact Option.mem_toList.mpr moved
    · trivial
    · trivial
  refine call_keeps (libc := libc) head rfl (fun m' same => ⟨_, at'.same same⟩) asks
    ⟨legal, proper, by
      rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact fun folder' inode' is named => by
          rw [below] at is
          cases is
          rw [loaded.named] at named
          cases named
          exact mine, .inl careful⟩ served ?_
  intro m1 reply k' result id count role' plain1 program1 _ inside well took
  have same1 := Same.plain plain1
  have free1 := free.same same1
  cases reply with
  | done =>
    cases took
    have changed : FvapiSpec.StoreNative.renamed k (callOf libc) = some k' := by
      rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Option.mem_toList.mp inside
    have kept := at'.kept closed careful inside
    have held := renamed_held changed
    have table := same_table plain1 at'.table
    have now : At I m1 k' t :=
      ⟨kept.1, kept.2, table.keeps rfl rfl rfl rfl table.buffers held.1 held.2⟩
    have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role')
      (before := m1) (m := m1) (value := 0) (c := .publish
        (Fvapi.Store.ModelIO.joined parent temp) (Fvapi.Store.ModelIO.joined parent final) role
          mode) trivial
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 plain2 program2 _ => ?_
    have plain2 := plain2.trans settled.1
    exact next m2 k' inode (same1.trans (.plain plain2))
      (program2.trans program1) (renamed_honest changed) (now.same plain2)
      (fun _ => left k' changed) (.inr (names k' changed)) (goes k' changed)
  | errno code =>
    -- The name was free: a sick machine alone says that it is taken.
    have sick' : sick := by
      rcases fresh with sick' | clear
      · exact sick'
      rcases well with sick' | well
      · exact sick'
      rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact by
          obtain ⟨_, folder', is, bound⟩ := well
          rw [below] at is
          cases is
          rw [clear] at bound
          cases bound
    cases code with
    | zero => cases took
    | succ code =>
    have : result = .error (.io (callName (.publish (Fvapi.Store.ModelIO.joined parent temp)
        (Fvapi.Store.ModelIO.joined parent final) role mode)) (.errno (code + 1)) none) :=
      (Option.some.inj took).symm
    subst this
    have ways : k' = k ∨ FvapiSpec.StoreNative.renamed k (callOf libc) = some k' := by
      rcases which with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact errno_same (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ _ h => by cases h) inside
    have honest1 : k'.honest = k.honest := by
      rcases ways with rfl | changed
      · rfl
      · exact renamed_honest changed
    have now : At I m1 k' t := (at'.failed closed careful noClose inside).same plain1
    have failed := settle_failed (hash := hash) (id := id) (count := count) (role := role')
      (code := code + 1) (c := .publish (Fvapi.Store.ModelIO.joined parent temp)
        (Fvapi.Store.ModelIO.joined parent final) role mode) rfl free1.first
    generalize @settle Held (Held.world hash) m1 (.publish (Fvapi.Store.ModelIO.joined parent temp)
      (Fvapi.Store.ModelIO.joined parent final) role mode) id count role' _ = s at failed ⊢
    cases failed with
    | ends is after' _ => exact ends_keeps sick' now is after'
    | again _ once => cases once
    | existing is => cases is
    | taken is => cases is
    | reused is' _ job' _ plain2 after' _ =>
      cases is'
      rw [same1.job.trans active] at job'
      cases job'
      obtain ⟨i, hook, program'⟩ := after'
      refine hook_keeps hook program' ⟨_, now.same plain2⟩ fun m2 plain3 program2 _ => ?_
      have plain3 := plain3.trans plain2
      have same2 := same1.trans (.plain plain3)
      refine reuse_keeps (rest := (if mode = .renameNoReplace then
          Fvapi.Store.ModelIO.calls [.unlink (Fvapi.Store.ModelIO.joined parent temp) job.role]
            else []) ++ rest) sick' closed under device component dollar lasting (now.same plain3)
        (free.same same2) (fun h => honest1.trans (is h)) (same2.job.trans active)
        (program2.trans (by rw [program1]; rfl)) ?_
      intro m3 k3 inode3 same3 program3 honest3 live3 at3 filed
      have same3 := same2.trans same3
      have mine3 : ∀ inode', k3.disk.live.binding folder.id temp = some inode' →
          found.inode inode' = none := by
        intro inode' named
        rw [live3] at named
        rcases ways with rfl | changed
        · rw [loaded.named] at named
          cases named
          exact mine
        · exact left _ changed inode' named
      rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · obtain ⟨d3, place3, file3, _⟩ := under.place at3 tempComponent tempOther
        have at3' : At (fun p => I p ∧ Filed honest folder.id final folder.device
            job.bytes.data.toList inode3 p) m3 k3 t := ⟨at3.whole, ⟨at3.holds, filed⟩, at3.table⟩
        refine stronger (J := fun p => I p ∧ Filed honest folder.id final folder.device
            job.bytes.data.toList inode3 p) (reached := fun m' k' => Same m m' ∧
              m'.program = rest ∧ k'.honest = k.honest ∧ At I m' k' t ∧
              Filed honest folder.id final folder.device job.bytes.data.toList inode3 k'.disk)
          (fun _ both => both.1) ?_
          fun m' k'' ⟨same4, program4, honest4, at4, filed4⟩ =>
            next m' k'' inode3 same4 program4 honest4 at4 (fun is => by cases is)
              (.inl sick') filed4
        refine unlink_keeps (kept_and closed (kept_filed lasting)) (under.below at3)
          (under.inner _ at3.holds) (under.guard.wider fun _ both => both.1) temporary tempComponent
          mine3 (.inl sick') at3' (program3.trans rfl) (free.same same3).first ?_ ?_
        · show (Held.place m3 _).map _ = _
          rw [place3, ← file3]
          rfl
        · intro m' k'' plain4 program4 honest4 _ _ at4
          exact .reach ⟨same3.trans (.plain plain4), program4,
            honest4.trans (honest3.trans honest1), ⟨at4.whole, at4.holds.1, at4.table⟩,
            at4.holds.2⟩
      · exact next m3 k3 inode3 same3 (program3.trans rfl)
          (honest3.trans honest1) at3 (fun _ => mine3) (.inl sick') filed
  | _ => cases took

end Steps

end FvapiProof.Store.CrashPublish
