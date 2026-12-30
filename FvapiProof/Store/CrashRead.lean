import FvapiProof.Store.Runs
import FvapiProof.Store.CrashMoves

open private Fvapi.Store.Held.moved Fvapi.Store.Held.buffered Fvapi.Store.Held.told
  Fvapi.Store.Held.entry Fvapi.Store.Held.reused Fvapi.Store.Held.facts from Fvapi.Store.Held
open private Fvapi.Store.ModelIO.action from Fvapi.Store.ModelIO

/-! U4B, B5: a file read to its end, + the comparison of one that is there already with the job that
would write it (contract `docs/contracts/U4B-native.md` § 4). -/
namespace FvapiProof.Store.CrashRead

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Legal after advanced)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves

theorem width_bounds (m : MachineOf Held) (d : Description) :
    0 < Held.width m d ∧ Held.width m d ≤ 1073741824 := by
  unfold Held.width
  dsimp only
  split
  · exact ⟨by decide, by decide⟩
  · split
    · next inside => exact ⟨by omega, Nat.min_le_left _ _⟩
    · split
      · next inside => exact ⟨by omega, by omega⟩
      · exact ⟨by decide, by decide⟩

section Read

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Quiet ask]
  {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop} {rest : List Instruction} {k : Kernel}

/-- One read of the latest descriptor: the file's next bytes, or none, which means its end unless
the storage is sick. -/
theorem read_keeps {slot : String} {s : List Open} {o : Open} {node : FvapiSpec.Store.Inode}
    {place : Nat} (closed : Kept I) (guard : Guard I s place) (onside : node.device = place)
    (named : o.slot = slot) (there : k.node o.file = some node)
    (regular : node.kind = .regular) {m : MachineOf Held}
    (at' : At I m k (s ++ [o])) (head : m.program = .before (.read slot) :: rest)
    (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held) (found : Description) (bytes : Fvapi.Store.Bytes),
      view found = o.view → bytes.data.toList = (node.bytes.drop o.position).take bytes.size →
      sick ∨ (bytes.size = 0 → node.bytes.length ≤ o.position) →
      work { m' with readBuffers := m.readBuffers } = work m →
      m'.readBuffers = m.readBuffers.filter (fun item => item.1 != o.id) ++
        [(o.id, Fvapi.Store.Held.buffered m found bytes)] →
      m'.program = (if 0 < bytes.size then .before (.read slot) :: rest else rest) →
      At I m' (advanced k o.file bytes.size)
        (s ++ [{ o with position := o.position + bytes.size }]) →
      Keeps hash sick ask (Good I) done m' (advanced k o.file bytes.size)) :
    Keeps hash sick ask (Good I) done m k := by
  obtain ⟨d, found, seen⟩ := at'.table.slot (slot := slot) (o := o) (by simp [named])
  have file : d.fd = o.file := by
    simp only [view, Open.view, Prod.mk.injEq] at seen
    exact seen.2.1
  have held := at'.table.held o (List.mem_append_right _ List.mem_cons_self)
  refine steady_keeps (libc := .read o.file (Held.width m d)) closed rfl (fun _ _ h => by cases h)
    (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) trivial ?_ (Quiet.quiet rfl) ?_ m
    (by obtain ⟨top, live, own⟩ := guard.top _ at'.holds
        exact ⟨(guard.one o).guarded at', node, top, there, live, onside.trans own.symm⟩)
    at' head first ?_ ?_
  · refine ⟨?_, width_bounds m d⟩
    show k.kind o.file = _
    unfold Kernel.kind
    rw [there, Option.map_some, regular]
  · intro k' inside
    exact List.mem_singleton.mp inside
  · show ((description m slot).toOption.map fun found => Files.Call.read found.fd _) = _
    rw [found]
    exact congrArg (fun fd => some (Files.Call.read fd _)) file
  · intro m1 after' reply k' value id count role same program inside healthy well took
    obtain ⟨bytes, rfl, d', there', rfl, rfl⟩ : ∃ bytes, reply = .bytes bytes ∧
        ∃ d', (description m1 slot).toOption = some d' ∧
          after' = { Fvapi.Store.Held.moved m1 d' bytes.size with
            readBuffers := m1.readBuffers.filter (fun item => item.1 != d'.id) ++
              [(d'.id, Fvapi.Store.Held.buffered m1 d' bytes)] } ∧ bytes.size = value := by
      cases reply with
      | bytes bytes =>
        refine ⟨bytes, rfl, ?_⟩
        obtain ⟨d', there, rest'⟩ := Option.bind_eq_some_iff.mp took
        split at rest'
        · cases rest'
        · cases rest'; exact ⟨d', there, rfl, rfl⟩
      | errno code => exact absurd rfl (well code)
      | _ => cases took
    have at1 := at'.same same
    obtain ⟨d1, found1, seen1⟩ := at1.table.slot (slot := slot) (o := o) (by simp [named])
    rw [found1] at there'
    obtain rfl : d1 = d' := Option.some.inj there'
    have known : d1.id = o.id := congrArg Prod.fst seen1
    have told : bytes.data.toList = (node.bytes.drop o.position).take bytes.size ∧
        k' = advanced k o.file bytes.size := by
      simp only [replyOf, callOf, after, there, held] at inside
      split at inside
      · next right =>
        rw [← FvapiProof.Bytes.size_toList] at right inside
        exact ⟨right.2.2, List.mem_singleton.mp inside⟩
      · cases inside
    obtain ⟨told, rfl⟩ := told
    have table := at1.table.moves (k' := advanced k o.file bytes.size)
      (m' := { Fvapi.Store.Held.moved m1 d1 bytes.size with
        readBuffers := m1.readBuffers.filter (fun item => item.1 != d1.id) ++
          [(d1.id, Fvapi.Store.Held.buffered m1 d1 bytes)] }) bytes.size
      (by
        show ((Fvapi.Store.Held.moved m1 d1 bytes.size).descriptions).map view = _
        unfold Fvapi.Store.Held.moved
        rw [known]) rfl rfl rfl
      (by
        intro buffer inside
        rcases List.mem_append.mp inside with old | new
        · exact at1.table.buffers buffer (List.mem_filter.mp old).1
        · rw [List.mem_singleton.mp new, known]
          exact List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)) rfl rfl
    have settled := settle_read (hash := hash) (id := id) (count := count) (role := role)
      (before := m1) (slot := slot) (value := bytes.size)
      (m := { Fvapi.Store.Held.moved m1 d1 bytes.size with
        readBuffers := m1.readBuffers.filter (fun item => item.1 != d1.id) ++
          [(d1.id, Fvapi.Store.Held.buffered m1 d1 bytes)] })
    have now : At I { Fvapi.Store.Held.moved m1 d1 bytes.size with
        readBuffers := m1.readBuffers.filter (fun item => item.1 != d1.id) ++
          [(d1.id, Fvapi.Store.Held.buffered m1 d1 bytes)] } (advanced k o.file bytes.size)
        (s ++ [{ o with position := o.position + bytes.size }]) := ⟨at'.whole, at'.holds, table⟩
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    have same2 := same2.trans settled.1
    have buffers := same_of same2 MachineOf.readBuffers fun _ => rfl
    have old := same_of same MachineOf.readBuffers fun _ => rfl
    refine next m2 d1 bytes seen1 told (healthy.imp_right fun moved none' => ?_) ?_ ?_
      (program2.trans ?_) (now.same same2)
    · rcases moved with some' | ⟨held', node', is, there2, over⟩
      · exact absurd (List.eq_nil_of_length_eq_zero none') some'
      · rw [held] at is
        rw [there] at there2
        cases is
        cases there2
        exact over
    · refine (show _ = work { m2 with readBuffers := m1.readBuffers } by rw [old]).trans ?_
      refine Eq.trans ?_ (work_plain same)
      have := congrArg
        (fun x : MachineOf Held => work { x with readBuffers := m1.readBuffers }) same2
      exact this
    · rw [buffers, ← known, ← old]
      show _ ++ [(d1.id, Fvapi.Store.Held.buffered m1 d1 bytes)] = _
      rw [same_of same (fun m => Fvapi.Store.Held.buffered m d1 bytes) fun _ => rfl]
    · show (if 0 < bytes.size then .before (.read slot) :: m1.program else m1.program) = _
      rw [program]

/-- What the comparison of a file with its job has found: no difference so far. -/
def Alike (m : MachineOf Held) (o : Open) (file : List UInt8) (job : Fvapi.Store.Bytes) : Prop :=
  (((m.readBuffers.find? fun item => item.1 == o.id).map Prod.snd).getD .empty).size = 0 →
    job.data.toList.take o.position = file.take o.position

theorem alike_next {m m' : MachineOf Held} {o : Open} {file : List UInt8} {job : FileJob}
    {found : Description} {bytes : Fvapi.Store.Bytes} (alike : Alike m o file job.bytes)
    (active : m.activeJob = some job) (seen : view found = o.view)
    (told : bytes.data.toList = (file.drop o.position).take bytes.size)
    (buffers : m'.readBuffers = m.readBuffers.filter (fun item => item.1 != o.id) ++
      [(o.id, Fvapi.Store.Held.buffered m found bytes)]) :
    Alike m' { o with position := o.position + bytes.size } file job.bytes ∧
      (bytes.size = 0 → (m'.readBuffers.find? fun item => item.1 == o.id).map Prod.snd =
        some .empty → o.position = job.bytes.size) := by
  have id : found.id = o.id := congrArg Prod.fst seen
  have position : found.position = o.position := by
    simp only [view, Open.view, Prod.mk.injEq] at seen
    exact seen.2.2.2.2.1
  have latest : (m'.readBuffers.find? fun item => item.1 == o.id) =
      some (o.id, Fvapi.Store.Held.buffered m found bytes) := by
    rw [buffers, List.find?_append, List.find?_eq_none.mpr]
    · simp
    · intro item inside
      have := (List.mem_filter.mp inside).2
      simpa using this
  have right : (Fvapi.Store.Held.buffered m found bytes).size = 0 →
      (((m.readBuffers.find? fun item => item.1 == o.id).map Prod.snd).getD .empty).size = 0 ∧
        sameRun job.bytes o.position bytes 0 bytes.size = true ∧
          (bytes.size = 0 → o.position = job.bytes.size) := by
    unfold Fvapi.Store.Held.buffered
    simp only [active, id, position]
    intro none
    split at none
    · next all => exact all
    · cases none
  constructor
  · intro none
    simp only [latest, Option.map_some, Option.getD_some] at none
    obtain ⟨before, run, _⟩ := right none
    have before := alike before
    rw [Runs.sameRun_prefix _ _ _ _ _ (by omega), List.drop_zero] at run
    have whole : bytes.data.toList.take bytes.size = bytes.data.toList :=
      List.take_of_length_le (Nat.le_of_eq (FvapiProof.Bytes.size_toList bytes).symm)
    rw [whole] at run
    have run := List.isPrefixOf_iff_prefix.mp run
    show job.bytes.data.toList.take (o.position + bytes.size) =
      file.take (o.position + bytes.size)
    rw [List.take_add, List.take_add, before, ← told]
    refine congrArg _ ?_
    rw [List.prefix_iff_eq_take.mp run, ← FvapiProof.Bytes.size_toList]
  · intro none empty
    rw [latest] at empty
    have empty : Fvapi.Store.Held.buffered m found bytes = .empty := Option.some.inj empty
    exact (right (by rw [empty]; rfl)).2.2 none

/-- The comparison's end: no difference was found up to the size that `fstat` told. -/
theorem equal_ran {m m' : MachineOf Held} {s : List Open} {o : Open} {path : String}
    {job : Fvapi.Store.Bytes} {facts : Files.Facts} (table : Table m k (s ++ [o]))
    (here : o.path = path) (told : o.facts = some facts)
    (buffer : (m.readBuffers.any fun item => item.1 == o.id) = true)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m (.equalBytes path job) = .ok m') :
    m' = m ∧ (m.readBuffers.find? fun item => item.1 == o.id).map Prod.snd = some .empty ∧
      o.position = facts.size := by
  have same := find_same (xs := m.descriptions.reverse) (ys := (s ++ [o]).reverse) (f := view)
    (g := Open.view)
    (p := fun item => !item.closed && (Fvapi.Store.Held.entry m item).any (·.path == path) &&
      m.readBuffers.any (·.1 == item.id))
    (q := fun item => item.path == path && m.readBuffers.any (·.1 == item.id))
    (by rw [List.map_reverse, List.map_reverse, table.same]) (by
      intro d _ x inside same
      simp only [view, Open.view, Prod.mk.injEq] at same
      have entry := table.entry x (List.mem_reverse.mp inside)
      unfold Fvapi.Store.Held.entry
      rw [same.1, entry, same.2.2.2.2.2]
      simp)
  have last : (s ++ [o]).reverse.find? (fun item => item.path == path &&
      m.readBuffers.any (·.1 == item.id)) = some o := by
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons,
      buffer, here]
    simp
  rw [last] at same
  obtain ⟨d, found, seen⟩ := Option.map_eq_some_iff.mp same
  simp only [view, Open.view, Prod.mk.injEq] at seen
  have entry := table.entry o (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨kind, number, reader⟩ : ∃ kind number,
      @World.reused Held (Held.world hash) m path = .ok (d, ⟨kind, number, facts.size⟩) := by
    show ∃ kind number, Fvapi.Store.Held.reused m path = _
    unfold Fvapi.Store.Held.reused Fvapi.Store.Held.facts
    rw [found]
    dsimp only
    rw [show Fvapi.Store.Held.entry m d = some ⟨o.id, o.path, some facts⟩ by
      unfold Fvapi.Store.Held.entry; rw [seen.1, entry, told]]
    exact ⟨_, _, rfl⟩
  unfold Fvapi.Store.ModelIO.action at ran
  simp only [reader] at ran
  dsimp only [bind, Except.bind, pure, Except.pure] at ran
  split at ran
  · next all =>
    rw [seen.1, seen.2.2.2.2.1] at all
    exact ⟨(Except.ok.inj ran).symm, all.2.1, all.2.2⟩
  · cases ran

/-- A file that is there already, compared with the job that would write it: equal, or the run ends.
-/
theorem compare_keeps {s : List Open} {node : FvapiSpec.Store.Inode} {path : String}
    {job : FileJob} {facts : Files.Facts} {id file inode place position : Nat} {slot role : String}
    {m : MachineOf Held} {k : Kernel} (sick' : sick) (closed : Kept I) (guard : Guard I s place)
    (onside : node.device = place) (regular : node.kind = .regular)
    (sized : facts.size = node.bytes.length) (there : k.node file = some node)
    (at' : At I m k (s ++ [⟨id, file, slot, role, own path, inode, position, some facts, false⟩]))
    (plainPath : own path = path) (active : m.activeJob = some job)
    (alike : Alike m ⟨id, file, slot, role, own path, inode, position, some facts, false⟩
      node.bytes job.bytes)
    (head : m.program = .before (.read slot) :: .equalBytes path job.bytes :: rest)
    (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (position' : Nat),
      work { m' with readBuffers := m.readBuffers } = work m → m'.program = rest →
      k'.disk = k.disk → k'.honest = k.honest → k'.node file = some node →
      At I m' k' (s ++ [⟨id, file, slot, role, own path, inode, position', some facts, false⟩]) →
      node.bytes = job.bytes.data.toList → Keeps hash sick ask (Good I) done m' k') :
    Keeps hash sick ask (Good I) done m k := by
  obtain ⟨left, few⟩ : ∃ left, node.bytes.length - position ≤ left := ⟨_, Nat.le_refl _⟩
  induction left using Nat.strongRecOn generalizing m k position with
  | ind left ih =>
  refine read_keeps closed guard onside rfl there regular at' head first ?_
  intro m1 found bytes seen told _ work1 buffers1 program1 at1
  have active1 : m1.activeJob = some job :=
    (work_of (m := m) (m' := { m1 with readBuffers := m.readBuffers }) work1 MachineOf.activeJob
      fun _ => rfl).trans active
  have first1 : m1.primaryError = none :=
    (work_of (m := m) (m' := { m1 with readBuffers := m.readBuffers }) work1
      MachineOf.primaryError fun _ => rfl).trans first
  have there1 : (advanced k file bytes.size).node file = some node := by
    have held := at1.table.held _ (List.mem_append_right _ List.mem_cons_self)
    have before := at'.table.held _ (List.mem_append_right _ List.mem_cons_self)
    unfold Kernel.node at there ⊢
    rw [before] at there
    rw [held]
    exact there
  obtain ⟨alike1, ended⟩ := alike_next alike active seen told buffers1
  split at program1
  · next some' =>
    have fits : bytes.size ≤ node.bytes.length - position := by
      have := congrArg List.length told
      rw [← FvapiProof.Bytes.size_toList, List.length_take, List.length_drop] at this
      dsimp only at this
      omega
    have fewer : node.bytes.length - (position + bytes.size) < left := by omega
    exact ih _ fewer there1 at1 active1 alike1 program1 first1
      (fun m2 k2 position2 work2 program2 disk2 honest2 there2 at2 =>
        next m2 k2 position2
          (by
            have := congrArg (fun x : MachineOf Held => work { x with
              readBuffers := m.readBuffers }) work2
            exact Eq.trans this work1) program2 disk2 honest2 there2 at2) (Nat.le_refl _)
  · next none =>
    have none : bytes.size = 0 := by omega
    refine inner_keeps program1 (fun _ _ _ _ h => by cases h) ⟨_, at1⟩ (fun _ _ _ => sick')
      fun m2 ran => ?_
    have table : Table { m1 with program := rest } (advanced k file bytes.size)
        (s ++ [⟨id, file, slot, role, own path, inode, position + bytes.size, some facts, false⟩])
          :=
      at1.table.keeps rfl rfl rfl rfl at1.table.buffers rfl rfl
    have ran' : m2 = { m1 with program := rest } ∧
        (m1.readBuffers.find? fun item => item.1 == id).map Prod.snd = some .empty ∧
          position + bytes.size = facts.size := by
      have buffer : (m1.readBuffers.any fun item => item.1 == id) = true := by
        rw [buffers1]; simp
      exact equal_ran table plainPath rfl buffer ran
    obtain ⟨rfl, empty, all⟩ := ran'
    have whole := alike1 (by
      show (((m1.readBuffers.find? fun item => item.1 == id).map Prod.snd).getD _).size = 0
      rw [empty]; rfl)
    have length := ended none empty
    refine next _ _ (position + bytes.size) ?_ rfl rfl rfl there1
      ⟨at1.whole, at1.holds, table⟩ ?_
    · exact work1
    · have whole : job.bytes.data.toList.take (position + bytes.size) =
          node.bytes.take (position + bytes.size) := whole
      rw [all, sized, List.take_of_length_le (Nat.le_refl _), ← sized, ← all, none,
        Nat.add_zero, show position = job.bytes.size from length,
        List.take_of_length_le (Nat.le_of_eq (FvapiProof.Bytes.size_toList _).symm)] at whole
      exact whole.symm

end Read

end FvapiProof.Store.CrashRead
