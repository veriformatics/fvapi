import FvapiProof.Bytes
import FvapiProof.Store.CrashMoves

open private Fvapi.Store.Held.moved from Fvapi.Store.Held
open private Fvapi.Store.ModelIO.chunks from Fvapi.Store.ModelIO

/-! U4B, B5: a file written under a temporary name (contract `docs/contracts/U4B-native.md` § 4). An
interrupted write may have left any part of its bytes behind: the next one starts at the same place
+ writes the same bytes over them. -/
namespace FvapiProof.Store.CrashWrite

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Legal after)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves

variable {found : FvapiSpec.Store.Image}

/-- A regular file with no name but one, as far as it is written. -/
structure Loaded (k : Kernel) (folder : Nat) (name : String) (inode device : Nat)
    (bytes : List UInt8) : Prop where
  named : k.disk.live.binding folder name = some inode
  alone : ∀ directory other, k.disk.live.binding directory other = some inode → other = name
  node : k.disk.live.inode inode = some ⟨inode, device, .regular, bytes⟩

/-- The same, + no barrier has covered it yet. -/
structure Fresh (k : Kernel) (folder : Nat) (name : String) (inode device : Nat)
    (bytes : List UInt8) : Prop extends Loaded k folder name inode device bytes where
  raw : Raw k.disk inode

section Loaded

variable {k k' : Kernel} {folder inode device file count : Nat} {name : String}
  {pre x left bytes : List UInt8}

theorem Loaded.loose (loaded : Loaded k folder name inode device bytes)
    (temporary : Temporary name) : Loose k.disk inode :=
  fun _ _ is => loaded.alone _ _ is ▸ temporary

theorem Loaded.same (loaded : Loaded k folder name inode device bytes)
    (live : k'.disk.live = k.disk.live) : Loaded k' folder name inode device bytes :=
  ⟨by rw [live]; exact loaded.named, by rw [live]; exact loaded.alone,
    by rw [live]; exact loaded.node⟩

theorem Fresh.same (fresh : Fresh k folder name inode device bytes)
    (disk : k'.disk = k.disk) : Fresh k' folder name inode device bytes :=
  ⟨fresh.toLoaded.same (by rw [disk]), by rw [disk]; exact fresh.raw⟩

/-- Overwriting what is already a part of the bytes to write. -/
theorem overwritten (part : x <+: left) (count : Nat) :
    (pre ++ x).take pre.length ++ left.take count ++
        (pre ++ x).drop (pre.length + (left.take count).length) =
      pre ++ (left.take count ++ x.drop count) := by
  have short := part.length_le
  have rest : x.drop (min count left.length) = x.drop count := by
    rcases Nat.le_total count left.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le short,
        List.drop_eq_nil_of_le (Nat.le_trans short h)]
  rw [List.take_left, List.length_take, List.drop_append, List.drop_eq_nil_of_le (by omega),
    Nat.add_sub_cancel_left, rest, List.nil_append, List.append_assoc]

theorem overwritten_part (part : x <+: left) (count : Nat) :
    left.take count ++ x.drop count <+: left := by
  obtain ⟨y, rfl⟩ := part
  rcases Nat.le_total count x.length with h | h
  · rw [List.take_append_of_le_length h, List.take_append_drop]
    exact List.prefix_append _ _
  · rw [List.drop_eq_nil_of_le h, List.append_nil]
    exact List.take_prefix _ _

theorem dropped (part : x <+: left) (count : Nat) : x.drop count <+: left.drop count := by
  obtain ⟨y, rfl⟩ := part
  exact ⟨_, List.drop_append.symm⟩

theorem Loaded.put {honest : Bool} (loaded : Loaded k folder name inode device (pre ++ x))
    (part : x <+: left) (held : k.descriptor file = some ⟨file, inode, pre.length⟩)
    (done : FvapiSpec.StoreNative.put { k with honest } file (left.take count) = some k') :
    Loaded k' folder name inode device (pre ++ (left.take count ++ x.drop count)) ∧
      k'.held = k.held ∧ k'.honest = honest := by
  have node : k.node file = some ⟨inode, device, .regular, pre ++ x⟩ := by
    unfold Kernel.node
    rw [held]
    exact loaded.node
  have held' : ({ k with honest } : Kernel).descriptor file = _ := held
  have node' : ({ k with honest } : Kernel).node file = _ := node
  unfold FvapiSpec.StoreNative.put at done
  rw [held', node'] at done
  simp only [Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ↓reduceIte,
    Option.some.injEq] at done
  subst done
  refine ⟨⟨loaded.named, loaded.alone, ?_⟩, rfl, rfl⟩
  show (FvapiSpec.Store.replaceInode k.disk.live _).inode inode = _
  rw [CrashDisk.inode_replace, ite_eq_left rfl, overwritten part]

theorem Fresh.put {honest : Bool} (fresh : Fresh k folder name inode device (pre ++ x))
    (part : x <+: left) (held : k.descriptor file = some ⟨file, inode, pre.length⟩)
    (done : FvapiSpec.StoreNative.put { k with honest } file (left.take count) = some k') :
    Fresh k' folder name inode device (pre ++ (left.take count ++ x.drop count)) ∧
      k'.held = k.held ∧ k'.honest = honest := by
  obtain ⟨loaded, rest⟩ := fresh.toLoaded.put part held done
  refine ⟨⟨loaded, ?_⟩, rest⟩
  have node : k.node file = some ⟨inode, device, .regular, pre ++ x⟩ := by
    unfold Kernel.node
    rw [held]
    exact fresh.node
  have held' : ({ k with honest } : Kernel).descriptor file = _ := held
  have node' : ({ k with honest } : Kernel).node file = _ := node
  unfold FvapiSpec.StoreNative.put at done
  rw [held', node'] at done
  simp only [Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ↓reduceIte,
    Option.some.injEq] at done
  subst done
  intro window inside here
  rcases List.mem_append.mp inside with other | own
  · have := (List.mem_filter.mp other).2
    simp only [here, bne_self_eq_false, Bool.false_eq_true] at this
  · obtain ⟨old, there, rfl⟩ := List.mem_map.mp own
    exact fresh.raw old (List.mem_filter.mp there).1 here

end Loaded

section Write

variable {hash : Hash} {sick : Prop} {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction}

theorem run_toList (bytes : Fvapi.Store.Bytes) (length : Nat) :
    (Fvapi.Store.run bytes 0 length).data.toList = bytes.data.toList.take length := by
  unfold Fvapi.Store.run
  split
  · next whole =>
    rw [List.take_of_length_le]
    rw [← FvapiProof.Bytes.size_toList]
    exact whole.2
  · rw [FvapiProof.Bytes.toList_extract]
    simp

/-- A write changes no name. -/
theorem put_names {k k' : Kernel} {file : Nat} {bytes : FvapiSpec.Store.Bytes}
    (done : FvapiSpec.StoreNative.put k file bytes = some k') :
    k'.disk.live.bindings = k.disk.live.bindings := by
  unfold FvapiSpec.StoreNative.put at done
  obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp done
  split at done
  · cases done
  · cases done; rfl

/-- What the tries of a write leave. -/
private structure Part (k : Kernel) (o : Open) (folder : Nat) (name : String) (device : Nat)
    (honest : Bool) (names : List FvapiSpec.Store.Binding) (pre left : List UInt8) : Prop where
  honest : k.honest = honest
  names : k.disk.live.bindings = names
  held : k.descriptor o.file = some ⟨o.file, o.inode, pre.length⟩
  loaded : ∃ x, x <+: left ∧ Fresh k folder name o.inode device (pre ++ x)

private theorem Part.node {k : Kernel} {o : Open} {folder device : Nat} {name : String}
    {honest : Bool} {names : List FvapiSpec.Store.Binding} {pre left : List UInt8}
    (part : Part k o folder name device honest names pre left) :
    ∃ x, k.node o.file = some ⟨o.inode, device, .regular, pre ++ x⟩ := by
  obtain ⟨x, _, loaded⟩ := part.loaded
  refine ⟨x, ?_⟩
  unfold Kernel.node
  rw [part.held]
  exact loaded.node

/-- Bytes written at the end of what the file already is. -/
theorem write_keeps {slot : String} {s : List Open} {folder device place : Nat} {name : String}
    {m : MachineOf Held} {k : Kernel} {o : Open} {pre x : List UInt8} {bytes : Fvapi.Store.Bytes}
    (closed : Kept I) (guard : Guard I s place) (temporary : Temporary name)
    (at' : At I m k (s ++ [o])) (named : o.slot = slot) (mine : found.inode o.inode = none)
    (place' : o.position = pre.length) (loaded : Fresh k folder name o.inode device (pre ++ x))
    (part : x <+: bytes.data.toList) (some' : 0 < bytes.size)
    (head : m.program = .before (.write slot bytes) :: rest) (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), work m' = work m → m'.program = rest →
      k'.honest = k.honest → k'.disk.live.bindings = k.disk.live.bindings →
      At I m' k' (s ++ [{ o with position := o.position + bytes.size }]) →
      Fresh k' folder name o.inode device (pre ++ bytes.data.toList) →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  obtain ⟨left, few⟩ : ∃ left, bytes.size ≤ left := ⟨_, Nat.le_refl _⟩
  induction left using Nat.strongRecOn generalizing m k o pre x bytes with
  | ind left ih =>
  have held := at'.table.held o (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨d, found, seen⟩ := at'.table.slot (slot := slot) (o := o) (by simp [named])
  have file : d.fd = o.file := by
    simp only [view, Open.view, Prod.mk.injEq] at seen
    exact seen.2.1
  have size := FvapiProof.Bytes.size_toList bytes
  have goes : ∀ k1, Part k1 o folder name device k.honest k.disk.live.bindings pre
      bytes.data.toList →
      Careful k1 (callOf (.write o.file (Fvapi.Store.run bytes 0 1073741824))) := by
    intro k1 here node is
    obtain ⟨x, _, loaded⟩ := here.loaded
    obtain ⟨_, node'⟩ := here.node
    rw [node'] at is
    cases is
    exact ⟨loaded.loose temporary, loaded.raw⟩
  refine asked_keeps (libc := .write o.file (Fvapi.Store.run bytes 0 1073741824))
    (J := fun k1 => Part k1 o folder name device k.honest k.disk.live.bindings pre
      bytes.data.toList) closed rfl
    (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h) goes ?_ ?_
    (fun k1 here node is => by
      obtain ⟨_, node'⟩ := here.node
      rw [node'] at is
      cases is
      exact mine) rfl (fun _ _ _ h => False.elim h) ?_ m k
    ⟨rfl, rfl, by rw [held, place'], x, part, loaded⟩ at' rfl head first ?_ ?_
  · intro k1 here
    obtain ⟨x, node⟩ := here.node
    refine ⟨?_, ?_, ?_⟩
    · show k1.kind o.file = _
      unfold Kernel.kind
      rw [node]
      rfl
    · rw [run_toList, List.length_take, ← size]
      omega
    · rw [run_toList, List.length_take]
      omega
  · intro m1 k1 here at1
    refine ⟨(guard.one o).guarded at1, fun node directory child is named => ?_⟩
    obtain ⟨x, _, loaded⟩ := here.loaded
    obtain ⟨_, node'⟩ := here.node
    rw [node'] at is
    cases is
    exact loaded.loose temporary directory child named
  · intro k1 here k' inside
    rcases List.mem_cons.mp inside with rfl | written
    · exact here
    · obtain ⟨count, _, done'⟩ := List.mem_filterMap.mp written
      obtain ⟨x, part, loaded⟩ := here.loaded
      rw [run_toList, List.take_take] at done'
      obtain ⟨loaded, held, honest⟩ := loaded.put part here.held done'
      refine ⟨honest.trans (by rw [here.honest]; simp), (put_names done').trans here.names, ?_, _,
        overwritten_part part _, loaded⟩
      unfold Kernel.descriptor
      rw [held]
      exact here.held
  · show ((description m slot).toOption.map fun found => Files.Call.write found.fd _) = _
    rw [found]
    exact congrArg (fun fd => some (Files.Call.write fd _)) file
  · intro m1 after' reply k1 k' value id count role here at1 same program inside moved well took
    obtain ⟨number, rfl, d', there, within, rfl, rfl⟩ : ∃ number, reply = .wrote number ∧
        ∃ d', (description m1 slot).toOption = some d' ∧
          ¬ min bytes.size 1073741824 < number ∧
          after' = Fvapi.Store.Held.moved m1 d' number ∧ number = value := by
      cases reply with
      | wrote number =>
        refine ⟨number, rfl, ?_⟩
        obtain ⟨d', there, rest'⟩ := Option.bind_eq_some_iff.mp took
        split at rest'
        · cases rest'
        · next within => cases rest'; exact ⟨d', there, within, rfl, rfl⟩
      | errno code => exact absurd rfl (well code)
      | _ => cases took
    obtain ⟨d1, found1, seen1⟩ := at1.table.slot (slot := slot) (o := o) (by simp [named])
    have known : d'.id = o.id := by
      rw [found1] at there
      cases there
      simp only [view, Open.view, Prod.mk.injEq] at seen1
      exact seen1.1
    have kept := at1.kept closed (goes k1 here) inside
    obtain ⟨x1, part1, loaded1⟩ := here.loaded
    obtain ⟨_, node1⟩ := here.node
    have whole : (bytes.data.toList.take number).length = number := by
      rw [List.length_take, ← size]; omega
    have wrote : k'.honest = k.honest ∧ k'.disk.live.bindings = k.disk.live.bindings ∧
        k'.locked = k1.locked ∧
        k'.held = (k1.held.map fun held => if held.file = o.file then
          { held with position := held.position + number } else held) ∧
        Fresh k' folder name o.inode device
          ((pre ++ bytes.data.toList.take number) ++ x1.drop number) := by
      have kind : k1.kind o.file = some .regular := by unfold Kernel.kind; rw [node1]; rfl
      simp only [replyOf, callOf, after, kind, ne_eq, not_true_eq_false, false_or] at inside
      split at inside
      · cases inside
      · split at inside
        · next none' =>
          subst none'
          rw [List.mem_singleton.mp inside]
          refine ⟨here.honest, here.names, rfl, ?_, ?_⟩
          · simp
          · simpa using loaded1
        · obtain ⟨k2, done', rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
          rw [run_toList, List.take_take] at done'
          have little : min number 1073741824 = number := by omega
          rw [little] at done'
          have same' : k1 = { k1 with honest := k1.honest } := rfl
          rw [same'] at done'
          obtain ⟨loaded2, held2, honest2⟩ := loaded1.put part1 here.held done'
          refine ⟨honest2.trans here.honest, (put_names done').trans here.names, ?_, ?_, ?_⟩
          · exact (put_held done').2
          · show k2.held.map _ = _
            rw [held2]
          · rw [List.append_assoc]
            exact loaded2.same rfl
    obtain ⟨honest', names', locked', held', loaded'⟩ := wrote
    have table := at1.table.moves (m' := Fvapi.Store.Held.moved m1 d' number) (k' := k') number
      (by unfold Fvapi.Store.Held.moved; rw [known]) rfl rfl rfl at1.table.buffers held' locked'
    have now : At I (Fvapi.Store.Held.moved m1 d' number) k'
        (s ++ [{ o with position := o.position + number }]) := ⟨kept.1, kept.2, table⟩
    have settled := settle_write (hash := hash) (id := id) (count := count) (role := role)
      (before := m1) (m := Fvapi.Store.Held.moved m1 d' number) (value := number) (slot := slot)
      (bytes := bytes)
    have busy : bytes.isEmpty = false := by
      unfold ByteArray.isEmpty
      simp only [beq_eq_false_iff_ne, ne_eq]
      omega
    have same' : work (Fvapi.Store.Held.moved m1 d' number) = work m :=
      (show _ = work m1 from rfl).trans (work_plain same)
    simp only [busy, Bool.false_eq_true, not_false_eq_true, and_true] at settled
    split at settled
    · next stuck =>
      refine ends_keeps (moved.elim (fun h => h) fun h => ?_) now settled.1 settled.2
      rw [stuck] at h
      exact absurd h (Nat.lt_irrefl 0)
    · next moves =>
      obtain ⟨i, hook, program'⟩ := settled.2
      refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
      have work2 : work m2 = work m := (work_plain (same2.trans settled.1)).trans same'
      have now2 := now.same (same2.trans settled.1)
      have first2 : m2.primaryError = none :=
        (work_of work2 MachineOf.primaryError fun _ => rfl).trans first
      split at program2
      · next more =>
        have rest' : (bytes.extract number bytes.size).data.toList =
            bytes.data.toList.drop number := by
          rw [FvapiProof.Bytes.toList_extract, List.take_of_length_le (Nat.le_of_eq size.symm)]
        have fewer : (bytes.extract number bytes.size).size < left := by
          rw [FvapiProof.Bytes.size_toList, rest', List.length_drop, ← size]
          omega
        refine ih _ fewer now2 named mine (by
            show o.position + number = _
            rw [List.length_append, whole, place']) loaded' (by
            rw [rest']; exact dropped part1 number) (by
            rw [FvapiProof.Bytes.size_toList, rest', List.length_drop, ← size]; omega)
          (program2.trans (congrArg _ program)) first2 ?_ (Nat.le_refl _)
        intro m' k'' work' program'' honest'' names'' at'' loaded''
        have total : o.position + number + (bytes.extract number bytes.size).size =
            o.position + bytes.size := by
          rw [FvapiProof.Bytes.size_toList (bytes.extract _ _), rest', List.length_drop, ← size]
          omega
        rw [rest', List.append_assoc, List.take_append_drop] at loaded''
        refine next m' k'' (work'.trans work2) program'' (honest''.trans honest')
          (names''.trans names') ?_ loaded''
        rw [← total]
        exact at''
      · next no =>
        have all : number = bytes.size := by omega
        have nothing : x1.drop number = [] := by
          refine List.drop_eq_nil_of_le (Nat.le_trans part1.length_le ?_)
          rw [← size]; omega
        rw [nothing, List.append_nil, List.take_of_length_le (by rw [← size]; omega)] at loaded'
        subst all
        exact next m2 k' work2 (program2.trans program) honest' names' now2 loaded'

/-- All bytes of a file, in as many writes as they take. -/
theorem chunks_keeps {s : List Open} {folder device place : Nat} {name : String}
    (closed : Kept I) (guard : Guard I s place) (temporary : Temporary name) :
    ∀ (fuel : Nat) {m : MachineOf Held} {k : Kernel} {o : Open} {pre : List UInt8}
      {bytes : Fvapi.Store.Bytes}, bytes.size ≤ fuel * 1073741824 → At I m k (s ++ [o]) →
      o.slot = "file" → found.inode o.inode = none → o.position = pre.length →
      Fresh k folder name o.inode device pre →
      m.program = Fvapi.Store.ModelIO.chunks fuel bytes ++ rest → m.primaryError = none →
      (∀ (m' : MachineOf Held) (k' : Kernel), work m' = work m → m'.program = rest →
        k'.honest = k.honest → k'.disk.live.bindings = k.disk.live.bindings →
        At I m' k' (s ++ [{ o with position := o.position + bytes.size }]) →
        Fresh k' folder name o.inode device (pre ++ bytes.data.toList) →
        Keeps hash sick (Mine found) (Good I) done m' k') →
      Keeps hash sick (Mine found) (Good I) done m k := by
  have nothing : ∀ {m : MachineOf Held} {k : Kernel} {o : Open} {pre : List UInt8}
      {bytes : Fvapi.Store.Bytes}, bytes.size = 0 → At I m k (s ++ [o]) →
      Fresh k folder name o.inode device pre → m.program = rest →
      (∀ (m' : MachineOf Held) (k' : Kernel), work m' = work m → m'.program = rest →
        k'.honest = k.honest → k'.disk.live.bindings = k.disk.live.bindings →
        At I m' k' (s ++ [{ o with position := o.position + bytes.size }]) →
        Fresh k' folder name o.inode device (pre ++ bytes.data.toList) →
        Keeps hash sick (Mine found) (Good I) done m' k') →
      Keeps hash sick (Mine found) (Good I) done m k := by
    intro m k o pre bytes none at' loaded head next
    have list : bytes.data.toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [← FvapiProof.Bytes.size_toList, none])
    refine next m k rfl head rfl rfl ?_ ?_
    · rw [none]
      exact at'
    · rw [list, List.append_nil]
      exact loaded
  intro fuel
  induction fuel with
  | zero =>
    intro m k o pre bytes small at' _ _ _ loaded head _ next
    exact nothing (by omega) at' loaded head next
  | succ fuel ih =>
    intro m k o pre bytes small at' slot mine position loaded head first next
    unfold Fvapi.Store.ModelIO.chunks at head
    split at head
    · next none => exact nothing none at' loaded head next
    · next some' =>
      split at head
      · exact write_keeps closed guard temporary (x := []) at' slot mine position
          (by rw [List.append_nil]; exact loaded) List.nil_prefix (Nat.pos_of_ne_zero some') head
          first next
      · next large =>
        have one : (bytes.extract 0 1073741824).size = 1073741824 := by
          rw [ByteArray.size_extract]; omega
        have two : (bytes.extract 1073741824 bytes.size).size = bytes.size - 1073741824 := by
          rw [ByteArray.size_extract]; omega
        have lists : (bytes.extract 0 1073741824).data.toList ++
            (bytes.extract 1073741824 bytes.size).data.toList = bytes.data.toList := by
          rw [FvapiProof.Bytes.toList_extract, FvapiProof.Bytes.toList_extract, List.drop_zero,
            List.take_of_length_le (Nat.le_of_eq (FvapiProof.Bytes.size_toList bytes).symm),
            List.take_append_drop]
        refine write_keeps closed guard temporary (x := []) at' slot mine position
          (by rw [List.append_nil]; exact loaded) List.nil_prefix (by rw [one]; decide)
          head first ?_
        intro m1 k1 work1 program1 honest1 names1 at1 loaded1
        refine ih (by rw [two]; omega) at1 slot mine (by
            rw [List.length_append, ← FvapiProof.Bytes.size_toList, position]) loaded1 program1
          ((work_of work1 MachineOf.primaryError fun _ => rfl).trans first) ?_
        intro m2 k2 work2 program2 honest2 names2 at2 loaded2
        refine next m2 k2 (work2.trans work1) program2 (honest2.trans honest1)
          (names2.trans names1) ?_ (by rw [← lists, ← List.append_assoc]; exact loaded2)
        have total : o.position + (bytes.extract 0 1073741824).size +
            (bytes.extract 1073741824 bytes.size).size = o.position + bytes.size := by
          rw [one, two]; omega
        rw [← total]
        exact at2

end Write

end FvapiProof.Store.CrashWrite
