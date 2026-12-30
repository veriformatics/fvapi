import FvapiProof.Store.CrashReplace
import Fvapi.Store.ModelWriter

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.emit from Fvapi.Store.ModelIO
open private Fvapi.Store.ModelWriter.dependencies Fvapi.Store.ModelWriter.generation
  Fvapi.Store.ModelWriter.current Fvapi.Store.ModelWriter.start Fvapi.Store.ModelWriter.calls
  from Fvapi.Store.ModelWriter

/-! U4B, B5: a batch's publication (contract `docs/contracts/U4B-native.md` § 4, O2 + O3): its
objects + their barriers, its generation + that one's barrier, CURRENT, the answers. Until CURRENT
is renamed the disk holds the old store, from then on the old one whole or the new one, whatever a
kernel answers. -/
namespace FvapiProof.Store.CrashPublication

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel)
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable
  FvapiProof.Store.CrashMoves FvapiProof.Store.CrashDisk FvapiProof.Store.CrashTemp
  FvapiProof.Store.CrashPublish FvapiProof.Store.CrashJob FvapiProof.Store.CrashStore
  FvapiProof.Store.CrashObjects FvapiProof.Store.CrashStands FvapiProof.Store.CrashReplace

variable {found : FvapiSpec.Store.Image}

/-- An instruction that asks no kernel + changes nothing but what the run records. -/
inductive Silent : Instruction → Prop
  | phase {name : String} : name ≠ "snapshot.installed" → Silent (.phase name)
  | completion {ticket : String} {generation : Nat} : Silent (.completion ticket generation)
  | unkeyed {index : Nat} : Silent (.unkeyedCompletion index)

section Steps

variable {hash : Hash} {sick : Prop} {rest : List Instruction} {t : List Open} {k : Kernel}

theorem silent_ran {m m' : MachineOf Held} {i : Instruction} (silent : Silent i)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m i = .ok m') :
    plain m' = plain m ∧ m'.program = m.program := by
  cases silent with
  | phase other =>
    have := hook_ran (.phase other) ran
    exact ⟨this.1, this.2.1⟩
  | completion =>
    unfold Fvapi.Store.ModelIO.action at ran
    dsimp only at ran
    split at ran
    · cases ran; exact ⟨rfl, rfl⟩
    · have := plain_emit ran
      exact ⟨this.1, this.2.1⟩
  | unkeyed =>
    unfold Fvapi.Store.ModelIO.action at ran
    have := plain_emit ran
    exact ⟨this.1, this.2.1⟩

theorem silent_keeps {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop} (sick' : sick) :
    ∀ {is : List Instruction} {m : MachineOf Held}, (∀ i ∈ is, Silent i) →
      At I m k t → m.program = is ++ rest →
      (∀ (m' : MachineOf Held), plain m' = plain m → m'.program = rest → At I m' k t →
        Keeps hash sick (Mine found) (Good I) done m' k) →
      Keeps hash sick (Mine found) (Good I) done m k
  | [], m, _, at', head, next => next m rfl head at'
  | i :: is, m, silent, at', head, next => by
    refine inner_keeps head (fun _ _ _ _ h => ?_) ⟨t, at'⟩ (fun _ _ _ => sick') (fun m1 ran => ?_)
      fun h => ?_
    · subst h
      cases silent _ List.mem_cons_self
    · have same := silent_ran (silent i List.mem_cons_self) ran
      have plain1 : plain m1 = plain m := same.1
      exact silent_keeps sick' (fun j inside => silent j (List.mem_cons_of_mem _ inside))
        (at'.same plain1) same.2 fun m2 plain2 program2 at2 =>
          next m2 (plain2.trans plain1) program2 at2
    · subst h
      cases silent _ List.mem_cons_self

variable {done : MachineOf Held → Kernel → Prop} {honest : Prop} {s : Site} {picks : List Choice}
  {root : Open} {top : Space → Open} {bytes : Fvapi.Store.Bytes}
  {objects : ObjectKey → Fvapi.Store.Bytes → Prop} {generation : RecordRef .generation}
  {number : Nat} {mode : NamespaceMode}

/-- The program of a publication, from its first object to the end of CURRENT's job. -/
def writes (mode : NamespaceMode) (items : List CacheEntry) (key : ObjectKey)
    (record bytes : Fvapi.Store.Bytes) (generation : RecordRef .generation) (number : Nat) :
    List Instruction :=
  jobs "object_temp" mode [] items ++
    (.before (.syncDirectory "records" "records") :: .before (.syncDirectory "blobs" "blobs") ::
      .phase "dependencies.durable" ::
      (jobs "generation_temp" mode ["generation.published"] [⟨key, record, .black⟩] ++
        (.before (.syncDirectory "records" "records") :: .phase "generation.durable" ::
          [.file ⟨"CURRENT", bytes, "current_temp", mode, .current generation number false⟩])))

/-- What a new root selects is there already, or the publication brings it. -/
def Covers (picks : List Choice) (items : List CacheEntry) (key : ObjectKey)
    (record : Fvapi.Store.Bytes) (objects : ObjectKey → Fvapi.Store.Bytes → Prop) : Prop :=
  ∀ wanted bytes, objects wanted bytes → (∃ c ∈ picks, c.objects wanted bytes) ∨
    (∃ item ∈ items, item.key = wanted ∧ item.bytes = bytes) ∨ wanted = key ∧ bytes = record

theorem writes_keeps {I : Disk → Prop} (sound : s.Sound) (named : ∀ other ∈ picks, other.Sound)
    (digests : ∀ key bytes, objects key bytes → Named key) (desk : Desk t s root top)
    (both : ∀ inode p, Stands honest s (⟨inode, bytes.data.toList, objects⟩ :: picks) p → I p)
    (new : ∀ inode p, Stands honest s [⟨inode, bytes.data.toList, objects⟩] p → I p)
    {items : List CacheEntry} (itemsNamed : ∀ item ∈ items, Named item.key) {key : ObjectKey}
    (keyNamed : Named key) (record' : key.space = .record) {record : Fvapi.Store.Bytes}
    (covers : Covers picks items key record objects) (sick' : sick) {m : MachineOf Held}
    (at' : At (Stands honest s picks) m k t) (free : Free m) (is : honest → k.honest = true)
    (head : m.program = writes mode items key record bytes generation number ++ rest)
    (next : ∀ (m' : MachineOf Held) (k' : Kernel) (inode : Nat),
      core m' = core (installed m) → Free m' → m'.program = rest → k'.honest = k.honest →
      At (Stands honest s [⟨inode, bytes.data.toList, objects⟩]) m' k' t →
      Keeps hash sick (Mine s.found) (Good I) done m' k') :
    Keeps hash sick (Mine s.found) (Good (Stands honest s picks))
      (Nears (hash := hash) (sick := sick) (ask := Swaps s.found) (Good (Stands honest s picks))
        (Keeps hash sick (Mine s.found) (Good I) done)) m k := by
  have device : ∀ space, Device t (s.space space).device := fun space => by
    rw [(sound.space space).2]
    exact desk.device
  have closed : Kept (Stands honest s picks) := kept_stands sound named
  have head : m.program = jobs "object_temp" mode [] items ++
      (.before (.syncDirectory "records" "records") :: .before (.syncDirectory "blobs" "blobs") ::
        .phase "dependencies.durable" ::
        (jobs "generation_temp" mode ["generation.published"] [⟨key, record, .black⟩] ++
          (.before (.syncDirectory "records" "records") :: .phase "generation.durable" ::
            .file ⟨"CURRENT", bytes, "current_temp", mode, .current generation number false⟩ ::
              rest))) := by
    rw [head]
    simp only [writes, List.append_assoc, List.cons_append, List.nil_append]
  -- What the old roots select + the new objects, once they are covered.
  let J : Disk → Prop := fun p => Stands honest s picks p ∧
    ∀ item ∈ items, Holds honest s.space item.key item.bytes p
  have closedJ : Kept J := by
    rintro k next call answer whole careful inside ⟨stands, holds⟩
    exact ⟨closed whole careful inside stands, fun item member =>
      kept_holds (itemsNamed item member) whole careful inside (holds item member)⟩
  refine stronger (J := Stands honest s picks) (reached := fun m' k' => core m' = core m ∧
    Free m' ∧ k'.honest = k.honest ∧ At J m' k' t ∧ m'.program =
      jobs "generation_temp" mode ["generation.published"] [⟨key, record, .black⟩] ++
        (.before (.syncDirectory "records" "records") :: .phase "generation.durable" ::
          .file ⟨"CURRENT", bytes, "current_temp", mode, .current generation number false⟩ ::
            rest)) (fun _ holds => holds) ?_ ?_
  · refine objects_keeps closed (desk.spaces sound fun _ holds => holds.frame) device
      (fun _ holds => holds.frame.tree) (by decide) (by decide) (keys := fun _ => False) itemsNamed
      at' free is (.inl sick') head ?_
    intro m1 k1 core1 free1 program1 honest1 _ at1 holds1
    refine phases_keeps (names := ["dependencies.durable"]) (by decide) at1 program1 ?_
    intro m2 plain2 program2 at2
    exact .reach ⟨(core_plain plain2).trans core1, free1.plain plain2, honest1,
      ⟨at2.whole, ⟨at2.holds, holds1⟩, at2.table⟩, program2⟩
  rintro m1 k1 ⟨core1, free1, honest1, at1, program1⟩
  have keyNamed' : ∀ item ∈ [(⟨key, record, .black⟩ : CacheEntry)], Named item.key := by
    intro item inside
    rw [List.mem_singleton.mp inside]
    exact keyNamed
  refine stronger (J := J) (reached := fun m' k' => core m' = core m ∧ Free m' ∧
    k'.honest = k.honest ∧ At J m' k' t ∧ Holds honest s.space key record k'.disk ∧ m'.program =
      .file ⟨"CURRENT", bytes, "current_temp", mode, .current generation number false⟩ :: rest)
    (fun p holds => holds.1) ?_ ?_
  · refine jobs_keeps device (by decide) (by decide) _ closedJ
      (keys := fun _ => False) (desk.spaces sound fun _ holds => holds.1.frame)
      (fun _ holds => holds.1.frame.tree) keyNamed' at1 free1 (fun h => honest1.trans (is h))
      (.inl sick') program1 ?_
    intro m2 k2 core2 free2 program2 honest2 _ at2 put2
    refine barrier_keeps (space := .record) closedJ
      (desk.spaces sound (fun _ holds => holds.1.frame) .record) at2 free2
      (fun h => honest2.trans (honest1.trans (is h))) program2
      (fun item inside _ => put2 item inside) ?_
    intro m3 k3 plain3 program3 honest3 _ at3 holds3
    refine phases_keeps (names := ["generation.durable"]) (by decide) at3 program3 ?_
    intro m4 plain4 program4 at4
    have same := plain4.trans plain3
    exact .reach ⟨(core_plain same).trans (core2.trans core1), free2.plain same,
      honest3.trans (honest2.trans honest1), at4,
      holds3 ⟨key, record, .black⟩ List.mem_cons_self record', program4⟩
  rintro m5 k5 ⟨core5, free5, honest5, at5, holds5, program5⟩
  refine current_keeps sound named digests desk both new sick'
    ⟨at5.whole, at5.holds.1, at5.table⟩ ?_ free5 (fun h => honest5.trans (is h)) program5 ?_
  · intro wanted bytes' known
    rcases covers wanted bytes' known with ⟨c, picked, known⟩ | ⟨item, member, rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact (at5.holds.1.chosen c picked).objects wanted bytes' known
    · exact at5.holds.2 item member
    · exact holds5
  · intro m6 k6 inode core6 free6 program6 honest6 at6
    refine next m6 k6 inode (core6.trans ?_) free6 program6 (honest6.trans honest5) at6
    show { core m5 with installed := true } = { core m with installed := true }
    rw [core5]

/-! The driver's own programs. -/

/-- A run's machine as it starts, whatever its program. -/
theorem start_at {I : Disk → Prop} {m : MachineOf Held} (at' : At I m k t)
    (program : List Instruction) :
    At I (Fvapi.Store.ModelWriter.start m program) k t ∧
      Free (Fvapi.Store.ModelWriter.start m program) :=
  ⟨⟨at'.whole, at'.holds, at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩,
    ⟨rfl, rfl, rfl⟩⟩

/-- Where a run's program ends: nothing is left of it but what it was for. -/
structure Ended (I : Disk → Prop) (first : MachineOf Held) (honest : Bool) (t : List Open)
    (m : MachineOf Held) (k : Kernel) : Prop where
  program : m.program = []
  core : core m = CrashTemp.core first
  free : Free m
  honest : k.honest = honest
  at' : At I m k t

/-- What the disk may be from CURRENT's rename on: the old store, or CURRENT renamed + no barrier
behind it yet, or the new store. -/
inductive Publishing (honest : Prop) (s : Site) (picks : List Choice)
    (bytes : Fvapi.Store.Bytes) (objects : ObjectKey → Fvapi.Store.Bytes → Prop) (p : Disk) : Prop
  | old : Stands honest s picks p → Publishing honest s picks bytes objects p
  | both {inode : Nat} : Stands honest s (⟨inode, bytes.data.toList, objects⟩ :: picks) p →
      Publishing honest s picks bytes objects p
  | new {inode : Nat} : Stands honest s [⟨inode, bytes.data.toList, objects⟩] p →
      Publishing honest s picks bytes objects p

private theorem answers_silent {tickets : List String} {generation : Nat} {unkeyed : List Nat} :
    ∀ i ∈ (tickets.flatMap fun ticket => [Instruction.completion ticket generation,
      .phase "completion.released"]) ++ unkeyed.map Instruction.unkeyedCompletion, Silent i := by
  intro i inside
  rcases List.mem_append.mp inside with inside | inside
  · obtain ⟨ticket, _, inside⟩ := List.mem_flatMap.mp inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact .completion
    · exact .phase (by decide)
  · obtain ⟨index, _, rfl⟩ := List.mem_map.mp inside
    exact .unkeyed

/-- What a batch publishes that changed nothing. -/
theorem publication_same {m : MachineOf Held} {before after : SealedRoot} {tickets : List String}
    {unkeyed : List Nat}
    (same : before.state.counters.operation = after.state.counters.operation) :
    ∃ is, (Fvapi.Store.ModelWriter.publication m mode before after tickets unkeyed).program =
      is ++ [] ∧ ∀ i ∈ is, Silent i := by
  refine ⟨.phase "batch.staged" :: ((tickets.flatMap fun ticket =>
    [Instruction.completion ticket after.state.generation, .phase "completion.released"]) ++
      unkeyed.map Instruction.unkeyedCompletion), ?_, fun i inside => ?_⟩
  · simp only [Fvapi.Store.ModelWriter.publication, Fvapi.Store.ModelWriter.start, same,
      ↓reduceIte, List.append_nil, List.nil_append, List.cons_append]
  · rcases List.mem_cons.mp inside with rfl | inside
    · exact .phase (by decide)
    · exact answers_silent i inside

/-- What one publishes that made a new root. -/
theorem publication_other {m : MachineOf Held} {before after : SealedRoot} {tickets : List String}
    {unkeyed : List Nat}
    (other : before.state.counters.operation ≠ after.state.counters.operation)
    {record : Fvapi.Store.Bytes}
    (generation : after.data.observe (objectKey (.record after.reference)) = .bytes record) :
    (Fvapi.Store.ModelWriter.publication m mode before after tickets unkeyed).program =
      .phase "batch.staged" :: (writes mode (after.data.cacheFor (after.fresh.filter fun key =>
        key != objectKey (.record after.reference))) (objectKey (.record after.reference)) record
          after.current ⟨after.reference.digest, after.reference.bytes⟩ after.state.generation ++
        ((tickets.flatMap fun ticket => [Instruction.completion ticket after.state.generation,
          .phase "completion.released"]) ++ unkeyed.map Instruction.unkeyedCompletion)) := by
  simp only [Fvapi.Store.ModelWriter.publication, Fvapi.Store.ModelWriter.start, other,
    ↓reduceIte, Fvapi.Store.ModelWriter.dependencies, Fvapi.Store.ModelWriter.generation,
    generation, Fvapi.Store.ModelWriter.current, Fvapi.Store.ModelWriter.calls, writes, jobs,
    List.map_cons, List.map_nil, List.append_nil, List.append_assoc, List.cons_append,
    List.nil_append, Bool.false_eq_true]

/-- A batch that changed nothing: no call. -/
theorem answers_keeps {I : Disk → Prop} {m : MachineOf Held} (at' : At I m k t)
    {before after : SealedRoot} {tickets : List String} {unkeyed : List Nat}
    (same : before.state.counters.operation = after.state.counters.operation) (sick' : sick) :
    Keeps hash sick (Mine found) (Good I)
      (Ended I (Fvapi.Store.ModelWriter.evaluation m) k.honest t)
      (Fvapi.Store.ModelWriter.publication m mode before after tickets unkeyed) k := by
  have started := start_at at' (Fvapi.Store.ModelWriter.publication m mode before after tickets
    unkeyed).program
  obtain ⟨_, program, silent⟩ := publication_same (m := m) (mode := mode) (tickets := tickets)
    (unkeyed := unkeyed) same
  refine silent_keeps sick' silent started.1 program ?_
  intro m1 plain1 program1 at1
  exact .reach ⟨program1, core_plain plain1, started.2.plain plain1, rfl, at1⟩

/-- A batch's publication, from its first instruction to its last. -/
theorem publication_keeps {honest : Prop} (sound : s.Sound) (named : ∀ other ∈ picks, other.Sound)
    (digests : ∀ key bytes, objects key bytes → Named key) (desk : Desk t s root top)
    {m : MachineOf Held} (at' : At (Stands honest s picks) m k t) (is : honest → k.honest = true)
    {before after : SealedRoot} {tickets : List String} {unkeyed : List Nat}
    (other : before.state.counters.operation ≠ after.state.counters.operation)
    {record : Fvapi.Store.Bytes}
    (generation : after.data.observe (objectKey (.record after.reference)) = .bytes record)
    (keys : ∀ item ∈ after.data.cacheFor (after.fresh.filter fun key =>
      key != objectKey (.record after.reference)), Named item.key)
    (keyNamed : Named (objectKey (.record after.reference)))
    (covers : Covers picks (after.data.cacheFor (after.fresh.filter fun key =>
      key != objectKey (.record after.reference))) (objectKey (.record after.reference)) record
      objects) (sick' : sick) :
    Keeps hash sick (Mine s.found) (Good (Stands honest s picks))
      (Nears (hash := hash) (sick := sick) (ask := Swaps s.found) (Good (Stands honest s picks))
        (Keeps hash sick (Mine s.found) (Good (Publishing honest s picks after.current objects))
          (Ended (fun p => ∃ inode, Stands honest s [⟨inode, after.current.data.toList, objects⟩] p)
            (installed (Fvapi.Store.ModelWriter.evaluation m)) k.honest t)))
      (Fvapi.Store.ModelWriter.publication m mode before after tickets unkeyed) k := by
  have started := start_at at' (Fvapi.Store.ModelWriter.publication m mode before after tickets
    unkeyed).program
  refine phases_keeps (names := ["batch.staged"]) (by decide)
    started.1 (publication_other other generation) ?_
  intro m1 plain1 program1 at1
  refine writes_keeps (I := Publishing honest s picks after.current objects) sound named digests
    desk (fun _ _ => .both) (fun _ _ => .new) keys keyNamed rfl covers
    sick' at1 (started.2.plain plain1) is program1 ?_
  intro m2 k2 inode core2 free2 program2 honest2 at2
  refine silent_keeps sick' (rest := []) answers_silent (⟨at2.whole, .new at2.holds, at2.table⟩ : At
    (Publishing honest s picks after.current objects) m2 k2 t)
    (program2.trans (List.append_nil _).symm) ?_
  intro m3 plain3 program3 at3
  refine .reach ⟨program3, (core_plain plain3).trans (core2.trans ?_), free2.plain plain3, honest2,
    at3.whole, ⟨inode, at2.holds⟩, at3.table⟩
  show { core m1 with installed := true } = _
  rw [core_plain plain1]
  rfl

end Steps

end FvapiProof.Store.CrashPublication
