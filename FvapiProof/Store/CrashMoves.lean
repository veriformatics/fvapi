import FvapiProof.Store.CrashAnswer
import FvapiProof.Store.CrashServed

open private Fvapi.Store.ModelIO.randomPurpose Fvapi.Store.ModelIO.closeFailed
  Fvapi.Store.ModelIO.retryable from Fvapi.Store.ModelIO
open private Fvapi.Store.Held.opened Fvapi.Store.Held.identified Fvapi.Store.Held.moved
  Fvapi.Store.Held.buffered Fvapi.Store.Held.facts Fvapi.Store.Held.told Fvapi.Store.Held.entry
  from Fvapi.Store.Held
open private Fvapi.Store.ModelIO.action from Fvapi.Store.ModelIO

/-! U4B, B5: one call of the store with everything a kernel may answer to it, as a step that a proof
about a program takes (contract `docs/contracts/U4B-native.md` § 4). `At I m k t`: a sound disk on
which `I` holds + the table of what is open. A call that fails ends the run or is asked again; `I`
holds throughout, since careful calls keep it (`CrashCalls.Kept`). Where the storage works (`¬
sick`) no call fails but one whose name is not there as it should: a lemma about such a call asks
for that. -/
namespace FvapiProof.Store.CrashMoves

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Legal Healthy Proper Guarded Latch Inner after)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable
open FvapiProof.Store.NativeKernel (Whole)

variable {found : FvapiSpec.Store.Image}

abbrev Disk := FvapiSpec.Store.Persistence

structure At (I : Disk → Prop) (m : MachineOf Held) (k : Kernel) (t : List Open) : Prop where
  whole : Whole k.disk k.next
  holds : I k.disk
  table : Table m k t

def Good (I : Disk → Prop) (m : MachineOf Held) (k : Kernel) : Prop := ∃ t, At I m k t

/-- What every call below the store's directory rests on: the lock is held, through a descriptor of
the file that LOCK names, + the directory is on this device. -/
structure Guard (I : Disk → Prop) (t : List Open) (device : Nat) : Prop where
  lock : ∃ o ∈ t, o.latched = true ∧ ∀ p, I p →
    p.live.binding p.root "LOCK" = some o.inode ∧ ∃ node, p.live.inode o.inode = some node
  top : ∀ p, I p → ∃ node, p.live.inode p.root = some node ∧ node.device = device

section Guard

variable {I J : Disk → Prop} {m : MachineOf Held} {k : Kernel} {t : List Open} {device : Nat}

theorem Guard.more (guard : Guard I t device) {t' : List Open} (sub : ∀ o ∈ t, o ∈ t') :
    Guard I t' device :=
  let ⟨o, inside, rest⟩ := guard.lock
  ⟨⟨o, sub o inside, rest⟩, guard.top⟩

theorem Guard.one (guard : Guard I t device) (o : Open) : Guard I (t ++ [o]) device :=
  guard.more fun _ => List.mem_append_left _

theorem Guard.wider (guard : Guard I t device) (wider : ∀ p, J p → I p) : Guard J t device :=
  let ⟨o, inside, flag, names⟩ := guard.lock
  ⟨⟨o, inside, flag, fun p holds => names p (wider p holds)⟩,
    fun p holds => guard.top p (wider p holds)⟩

theorem Guard.guarded (guard : Guard I t device) (at' : At I m k t) : Guarded k := by
  obtain ⟨o, inside, flag, names⟩ := guard.lock
  obtain ⟨named, node, live⟩ := names _ at'.holds
  refine ⟨o.file, (at'.table.latched inside flag).2, node, ?_, ?_⟩
  · unfold Kernel.node
    rw [at'.table.held o inside]
    exact live
  · rw [named, (NativeKernel.inode_some live).2]

theorem Guard.inner (guard : Guard I t device) (at' : At I m k t) {folder : Nat}
    {parent : FvapiSpec.Store.Inode} (below : k.folder folder = some parent)
    (inner : parent.id ≠ k.disk.parent) (same : parent.device = device) : Inner k folder :=
  let ⟨node, live, own⟩ := guard.top _ at'.holds
  ⟨parent, node, below, live, inner, same.trans own.symm⟩

end Guard

section Errors

variable {k next : Kernel} {code : Nat}

theorem put_held {honest : Bool} {file : Nat} {bytes : FvapiSpec.Store.Bytes}
    (done : FvapiSpec.StoreNative.put { k with honest } file bytes = some next) :
    next.held = k.held ∧ next.locked = k.locked := by
  unfold FvapiSpec.StoreNative.put at done
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at done
  obtain ⟨_, _, _, _, rest⟩ := done
  split at rest
  · cases rest
  · cases rest; exact ⟨rfl, rfl⟩

theorem renamed_held {call : FvapiSpec.StoreNative.Call}
    (changed : FvapiSpec.StoreNative.renamed k call = some next) :
    next.held = k.held ∧ next.locked = k.locked := by
  cases call <;> simp only [FvapiSpec.StoreNative.renamed, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at changed
  case makeDirectory =>
    obtain ⟨_, _, rest⟩ := changed; split at rest <;> cases rest; exact ⟨rfl, rfl⟩
  case createFile => obtain ⟨_, _, rest⟩ := changed; split at rest <;> cases rest; exact ⟨rfl, rfl⟩
  case renameNew =>
    obtain ⟨_, _, _, _, rest⟩ := changed; split at rest <;> cases rest; exact ⟨rfl, rfl⟩
  case link => obtain ⟨_, _, _, _, rest⟩ := changed; split at rest <;> cases rest; exact ⟨rfl, rfl⟩
  case unlink => obtain ⟨_, _, _, _, rest⟩ := changed; cases rest; exact ⟨rfl, rfl⟩
  case replace =>
    obtain ⟨_, _, _, _, rest⟩ := changed; split at rest <;> cases rest <;> exact ⟨rfl, rfl⟩
  all_goals cases changed

/-- A call that fails leaves the descriptors as they are, a close apart. -/
theorem errno_held {call : FvapiSpec.StoreNative.Call} (other : ∀ file, call ≠ .close file)
    (inside : next ∈ after k call (.errno code)) :
    next.held = k.held ∧ next.locked = k.locked := by
  unfold after at inside
  split at inside
  · cases inside
  · exact absurd rfl (other _)
  · exact absurd rfl (other _)
  · rw [List.mem_singleton.mp inside]; exact ⟨rfl, rfl⟩
  · rcases List.mem_cons.mp inside with rfl | some'
    · exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, done⟩ := List.mem_filterMap.mp some'
      exact put_held done
  · rcases List.mem_cons.mp inside with rfl | changed
    · exact ⟨rfl, rfl⟩
    · exact renamed_held (Option.mem_toList.mp changed)
  all_goals first
    | cases inside
    | (rename_i h; cases h)
    | skip

end Errors

section Answers

variable {I : Disk → Prop} {m m' : MachineOf Held} {k k' : Kernel} {t : List Open}

theorem At.same (at' : At I m k t) (same : plain m' = plain m) : At I m' k t :=
  ⟨at'.whole, at'.holds, same_table same at'.table⟩

/-- Whatever a careful call answers, the disk stays sound + keeps `I`. -/
theorem At.kept {call : FvapiSpec.StoreNative.Call} {answer : FvapiSpec.StoreNative.Reply}
    (at' : At I m k t) (closed : Kept I) (careful : Careful k call)
    (inside : k' ∈ after k call answer) : Whole k'.disk k'.next ∧ I k'.disk :=
  ⟨(NativeKernel.after_steps at'.whole inside).2, closed at'.whole careful inside at'.holds⟩

theorem At.failed {call : FvapiSpec.StoreNative.Call} {code : Nat} (at' : At I m k t)
    (closed : Kept I) (careful : Careful k call) (other : ∀ file, call ≠ .close file)
    (inside : k' ∈ after k call (.errno code)) : At I m k' t :=
  have kept := at'.kept closed careful inside
  have held := errno_held other inside
  ⟨kept.1, kept.2, at'.table.keeps rfl rfl rfl rfl at'.table.buffers held.1 held.2⟩

/-- An answer is an errno, or a good one. -/
theorem take_ways {c : ModelIO.Call} {reply : Files.Reply}
    {result : Except RuntimeError (MachineOf Held × Nat)}
    (calm : Fvapi.Store.ModelIO.randomPurpose c = none) (took : Held.take m c reply = some result) :
    (∃ code, reply = .errno code ∧ code ≠ 0 ∧
        result = .error (.io (callName c) (.errno code) none)) ∨
      (∀ code, reply ≠ .errno code) ∧ ∃ after' value, result = .ok (after', value) := by
  cases reply with
  | errno code =>
    refine .inl ⟨code, rfl, ?_⟩
    cases code with
    | zero => cases c <;> cases took
    | succ code =>
      refine ⟨Nat.succ_ne_zero code, ?_⟩
      cases c <;> exact (Option.some.inj took).symm
  | _ =>
    refine .inr ⟨fun _ h => (by cases h), ?_⟩
    cases c <;> first
      | (cases calm; done)
      | (cases took; done)
      | (cases took; exact ⟨_, _, rfl⟩)
      | (obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp took; exact ⟨_, _, rfl⟩)
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp took; exact ⟨_, _, rfl⟩)
      | (obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp took
         split at rest
         · cases rest
         · cases rest; exact ⟨_, _, rfl⟩)

end Answers

section Steps

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Quiet ask]
  {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}

omit [Quiet ask] in
/-- What a run that has failed owes from here on: nothing more happens. -/
theorem ends_keeps {m s : MachineOf Held} {k : Kernel} {t : List Open} {error : RuntimeError}
    (sick' : sick) (at' : At I m k t) (same : plain s = plain m) (then' : Then s [.abort error]) :
    Keeps hash sick ask (Good I) done s k :=
  let ⟨_, hook, program⟩ := then'
  hook_keeps hook program ⟨t, at'.same same⟩ fun _ same' program' _ =>
    abort_keeps sick' program' ⟨t, at'.same (same'.trans same)⟩

omit [Quiet ask] in
/-- A call with no way but an end or another try, asked until it is answered well: `J` = what its
tries leave of the kernel. -/
theorem asked_keeps {c : ModelIO.Call} {libc : Files.Call} {rest : List Instruction}
    {t : List Open} {J : Kernel → Prop} {home : String} (closed : Kept I)
    (calm : Fvapi.Store.ModelIO.randomPurpose c = none)
    (mkdir : ∀ path role, c ≠ .mkdir path role false)
    (create : ∀ path slot role, c ≠ .create path slot role)
    (publish : ∀ source target role mode, c ≠ .publish source target role mode)
    (close : ∀ slot, c ≠ .close slot) (other : ∀ file, callOf libc ≠ .close file)
    (careful : ∀ k, J k → Careful k (callOf libc)) (legal : ∀ k, J k → Legal k (callOf libc))
    (proper : ∀ (m : MachineOf Held) k, J k → At I m k t → Proper home k (callOf libc))
    (asked : ∀ k, J k → ask k (callOf libc)) (free : CrashServed.Named (callOf libc) = false)
    (refused : ∀ k, J k → ∀ code, Healthy k (callOf libc) (.errno code) → sick)
    (still : ∀ k, J k → ∀ k' ∈ after k (callOf libc) (.errno 4), J k')
    (m : MachineOf Held) (k : Kernel) (here : J k) (at' : At I m k t)
    (rooted : m.persistence.root.name = home) (head : m.program = .before c :: rest)
    (first : m.primaryError = none) (asks : Held.request m c = some libc)
    (good : ∀ (m1 after' : MachineOf Held) (reply : Files.Reply) (k1 k' : Kernel)
      (value id count : Nat) (role : String), J k1 → At I m1 k1 t → plain m1 = plain m →
      m1.program = rest → k' ∈ after k1 (callOf libc) (replyOf reply) →
      sick ∨ Healthy k1 (callOf libc) (replyOf reply) → (∀ code, reply ≠ .errno code) →
      Held.take m1 c reply = some (.ok (after', value)) →
      Keeps hash sick ask (Good I) done
        (@settle Held (Held.world hash) m1 c id count role (.ok (after', value))) k') :
    Keeps hash sick ask (Good I) done m k := by
  obtain ⟨left, few⟩ : ∃ left, 64 - m.retries ≤ left := ⟨_, Nat.le_refl _⟩
  induction left using Nat.strongRecOn generalizing m k with
  | ind left ih =>
    refine call_keeps head calm (fun m' same => ⟨t, at'.same same⟩) asks
      ⟨legal k here, rooted ▸ proper m k here at', asked k here, .inl (careful k here)⟩
      (.inr (CrashServed.legal_served (legal k here) free)) ?_
    intro m1 reply k' result id count role same program retries inside well took
    rcases take_ways calm took with ⟨code, rfl, some', rfl⟩ | ⟨told, after', value, rfl⟩
    · have first1 : m1.primaryError = none :=
        (same_of same MachineOf.primaryError fun _ => rfl).trans first
      have way := settle_failed (hash := hash) (id := id) (count := count) (role := role)
        (code := code) calm first1
      have now : At I m1 k' t := (at'.failed closed (careful k here) other inside).same same
      have open' : Fvapi.Store.ModelIO.closeFailed m1 c = m1 := by
        cases c <;> first | rfl | exact absurd rfl (close _)
      generalize @settle Held (Held.world hash) m1 c id count role
        (.error (.io (callName c) (.errno code) none)) = s at way ⊢
      cases way with
      | ends is after' =>
        exact ends_keeps (well.elim (fun h => h) (refused k here code)) now
          (is.trans (by rw [open'])) after'
      | again four _ more is after' tried =>
        subst four
        obtain ⟨i, hook, program'⟩ := after'
        refine hook_keeps hook program' ⟨t, now.same is⟩ fun m2 same2 program2 tried2 => ?_
        have same2 := same2.trans is
        have fewer : 64 - m2.retries < left := by omega
        refine ih _ fewer m2 k' (still k here k' inside) (now.same same2)
          ((same_of (same2.trans same) (fun m => m.persistence.root.name) fun _ => rfl).trans
            rooted)
          (program2.trans (by rw [program]))
          ((same_of (same2.trans same) MachineOf.primaryError fun _ => rfl).trans first)
          ((same_request (same2.trans same) c).trans asks) ?_ (Nat.le_refl _)
        intro m3 after3 reply3 k3 k4 value3 id3 count3 role3 here3 at3 same3
        exact good m3 after3 reply3 k3 k4 value3 id3 count3 role3 here3 at3
          (same3.trans (same2.trans same))
      | existing is => exact absurd is (mkdir _ _)
      | taken is => exact absurd is (create _ _ _)
      | reused is => exact absurd is (publish _ _ _ _)
    · exact good m1 after' reply k k' value id count role here (at'.same same) same program inside
        well told took

omit [Quiet ask] in
/-- The same where a try leaves nothing behind. -/
theorem steady_keeps {c : ModelIO.Call} {libc : Files.Call} {rest : List Instruction}
    {t : List Open} {k : Kernel} (closed : Kept I)
    (calm : Fvapi.Store.ModelIO.randomPurpose c = none)
    (mkdir : ∀ path role, c ≠ .mkdir path role false)
    (create : ∀ path slot role, c ≠ .create path slot role)
    (publish : ∀ source target role mode, c ≠ .publish source target role mode)
    (close : ∀ slot, c ≠ .close slot) (other : ∀ file, callOf libc ≠ .close file)
    (careful : Careful k (callOf libc)) (legal : Legal k (callOf libc))
    (asked : ask k (callOf libc))
    (still : ∀ k' ∈ after k (callOf libc) (.errno 4), k' = k) (m : MachineOf Held)
    (proper : Proper m.persistence.root.name k (callOf libc)) (at' : At I m k t)
    (head : m.program = .before c :: rest) (first : m.primaryError = none)
    (asks : Held.request m c = some libc)
    (good : ∀ (m1 after' : MachineOf Held) (reply : Files.Reply) (k' : Kernel)
      (value id count : Nat) (role : String), plain m1 = plain m → m1.program = rest →
      k' ∈ after k (callOf libc) (replyOf reply) →
      sick ∨ Healthy k (callOf libc) (replyOf reply) → (∀ code, reply ≠ .errno code) →
      Held.take m1 c reply = some (.ok (after', value)) →
      Keeps hash sick ask (Good I) done
        (@settle Held (Held.world hash) m1 c id count role (.ok (after', value))) k')
    (free : CrashServed.Named (callOf libc) = false := by rfl)
    (refused : ∀ code, Healthy k (callOf libc) (.errno code) → sick := by
      intro _ h; exact h.elim) :
    Keeps hash sick ask (Good I) done m k :=
  asked_keeps (J := (· = k)) closed calm mkdir create publish close other
    (fun _ is => is ▸ careful) (fun _ is => is ▸ legal) (fun _ _ is _ => is ▸ proper)
    (fun _ is => is ▸ asked) free (fun _ is => by subst is; exact refused)
    (fun _ is => by subst is; exact still) m k rfl at' rfl head first asks
    fun m1 after' reply k1 k' value id count role is _ => by
      subst is; exact good m1 after' reply k' value id count role

private theorem still_same {file code : Nat} {k k' : Kernel}
    (inside : k' ∈ after k (.sync file) (.errno (code + 4))) (four : code = 0) : k' = k := by
  subst four
  have := List.mem_singleton.mp inside
  rw [this]
  simp

/-- What a barrier that succeeded leaves: nothing new once one has failed. -/
def synced (k : Kernel) (node : FvapiSpec.Store.Inode) : Kernel :=
  { k with disk := if k.honest then FvapiSpec.StoreNative.barrier k.disk node else k.disk }

theorem synced_live (k : Kernel) (node : FvapiSpec.Store.Inode) :
    (synced k node).disk.live = k.disk.live := by
  unfold synced
  dsimp only
  split
  · exact CrashDisk.barrier_live _ _
  · rfl

theorem synced_safe {k : Kernel} {node : FvapiSpec.Store.Inode} (whole : Whole k.disk k.next)
    (live : k.disk.live.inode node.id = some node) (honest : k.honest = true) :
    CrashDisk.Safe (synced k node).disk node := by
  unfold synced
  simp only [honest, ↓reduceIte]
  exact CrashDisk.barrier_own whole live

/-- A barrier through an open descriptor. -/
theorem sync_keeps {c : ModelIO.Call} {file : Nat} {rest : List Instruction} {t : List Open}
    {k : Kernel} {node : FvapiSpec.Store.Inode} (closed : Kept I)
    (kind : (∃ slot, c = .syncFile slot) ∨ ∃ path role, c = .syncDirectory path role)
    (there : k.node file = some node)
    (sound : node.kind = .regular ∨ node.kind = .directory)
    (guarded : Guarded k ∨ Latch k file)
    {m : MachineOf Held} (at' : At I m k t) (head : m.program = .before c :: rest)
    (first : m.primaryError = none) (asks : Held.request m c = some (.sync file))
    (next : ∀ (m' : MachineOf Held), plain m' = plain m → m'.program = rest →
      At I m' (synced k node) t → Keeps hash sick ask (Good I) done m' (synced k node)) :
    Keeps hash sick ask (Good I) done m k := by
  refine steady_keeps (libc := .sync file) closed ?_ ?_ ?_ ?_ ?_ ?_ trivial ?_ (Quiet.quiet rfl) ?_
    m guarded at' head first asks ?_
  · rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · rintro _ _ rfl; rcases kind with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  · rintro _ _ _ rfl; rcases kind with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  · rintro _ _ _ _ rfl; rcases kind with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  · rintro _ rfl; rcases kind with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  · intro _ h; cases h
  · show k.kind file = _ ∨ k.kind file = _
    unfold Kernel.kind
    rw [there]
    exact sound.imp (congrArg some) (congrArg some)
  · intro k' inside
    exact still_same (code := 0) inside rfl
  · intro m1 after' reply k' value id count role same program inside _ well took
    have done' : reply = .done ∧ after' = m1 := by
      cases reply with
      | done =>
        rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases took <;> exact ⟨rfl, rfl⟩
      | errno code => exact absurd rfl (well code)
      | _ => rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases took
    obtain ⟨rfl, rfl⟩ := done'
    have moved : k' = synced k node := by
      simp only [replyOf, callOf, after, there, List.mem_singleton] at inside
      rw [inside]
      unfold synced
      split <;> rfl
    have kept := at'.kept closed (call := .sync file) (answer := .done) trivial inside
    subst moved
    have straight : Straight c := by rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
    have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role)
      (before := after') (m := after') (value := value) straight
    have now : At I after' (synced k node) t :=
      ⟨kept.1, kept.2, same_table same (at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl)⟩
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨t, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    exact next m2 ((same2.trans settled.1).trans same) (program2.trans program)
      (now.same (same2.trans settled.1))

end Steps

/-- The machine without its descriptors: what is left of its work on objects. -/
def work (m : MachineOf Held) : MachineOf Held :=
  { plain m with
    descriptions := [], nextDescription := 0, nextInode := 0, locked := none, lockCreated := false
    persistence := { m.persistence with entries := [] } }

theorem work_plain {m m' : MachineOf Held} (same : plain m' = plain m) : work m' = work m := by
  have : ∀ m : MachineOf Held, work m = work (plain m) := fun _ => rfl
  rw [this m', same, ← this]

theorem work_of {α : Type} {m m' : MachineOf Held} (same : work m' = work m)
    (f : MachineOf Held → α) (reads : ∀ m, f (work m) = f m) : f m' = f m := by
  rw [← reads m', same, reads m]

section Descriptors

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Quiet ask]
  {I : Disk → Prop}
  {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {k : Kernel}

private theorem errno_steady {call : FvapiSpec.StoreNative.Call} {k' : Kernel}
    (close : ∀ file, call ≠ .close file) (sync : ∀ file, call ≠ .sync file)
    (write : ∀ file bytes, call ≠ .write file bytes)
    (unnamed : FvapiSpec.StoreNative.renamed k call = none)
    (inside : k' ∈ after k call (.errno 4)) : k' = k := by
  unfold after at inside
  split at inside
  · cases inside
  · exact absurd rfl (close _)
  · exact absurd rfl (close _)
  · exact absurd rfl (sync _)
  · exact absurd rfl (write _ _)
  · rw [unnamed] at inside
    simpa using inside
  all_goals first
    | cases inside
    | (rename_i h; cases h)

/-- A name in an open directory opened: a directory, or any node to read. -/
theorem open_keeps {c : ModelIO.Call} {path slot role name : String} {folder : Nat}
    {mode : Files.OpenMode} {parent : FvapiSpec.Store.Inode} (closed : Kept I)
    (kind : c = .openDirectory path slot role ∨ c = .openRead path slot role)
    (below : k.folder folder = some parent)
    (component : FvapiSpec.StoreNative.Component name) (apart : Apart t slot role)
    {m : MachineOf Held}
    (proper : Proper m.persistence.root.name k (.openAt folder name (modeOf mode)))
    (there : sick ∨ ∃ node, k.disk.live.binding parent.id name = some node.id ∧
      k.disk.live.inode node.id = some node ∧ node.kind ≠ .symlink ∧
        FvapiSpec.StoreNative.opens (modeOf mode) node.kind = true)
    (at' : At I m k t) (head : m.program = .before c :: rest)
    (first : m.primaryError = none) (asks : Held.request m c = some (.openAt folder name mode))
    (next : ∀ (m' : MachineOf Held) (id file : Nat) (node : FvapiSpec.Store.Inode),
      k.disk.live.binding parent.id name = some node.id →
      k.disk.live.inode node.id = some node →
      FvapiSpec.StoreNative.opens (modeOf mode) node.kind = true →
      work m' = work m → m'.program = rest →
      At I m' { k with held := k.held ++ [⟨file, node.id, 0⟩] }
        (t ++ [⟨id, file, slot, role, own path, node.id, 0, none, false⟩]) →
      Keeps hash sick ask (Good I) done m' { k with held := k.held ++ [⟨file, node.id, 0⟩] }) :
    Keeps hash sick ask (Good I) done m k := by
  refine steady_keeps (libc := .openAt folder name mode) closed ?_ ?_ ?_ ?_ ?_ ?_ trivial ?_
    (Quiet.quiet rfl) ?_ m proper at' head first asks ?_ rfl ?_
  · rcases kind with rfl | rfl <;> rfl
  · rintro _ _ rfl; rcases kind with h | h <;> cases h
  · rintro _ _ _ rfl; rcases kind with h | h <;> cases h
  · rintro _ _ _ _ rfl; rcases kind with h | h <;> cases h
  · rintro _ rfl; rcases kind with h | h <;> cases h
  · intro _ h; cases h
  · exact ⟨by rw [below]; rfl, component⟩
  · intro k' inside
    exact errno_steady (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      rfl inside
  · intro m1 after' reply k' value id count role' same program inside _ well took
    have opened' : ∃ file, reply = .opened file ∧
        Fvapi.Store.Held.opened m1 path slot role file = some (after', value) := by
      cases reply with
      | opened file =>
        refine ⟨file, rfl, ?_⟩
        rcases kind with rfl | rfl
        · obtain ⟨x, is, same⟩ := Option.map_eq_some_iff.mp took
          cases same; exact is
        · obtain ⟨x, is, same⟩ := Option.map_eq_some_iff.mp took
          cases same; exact is
      | errno code => exact absurd rfl (well code)
      | _ => rcases kind with rfl | rfl <;> cases took
    obtain ⟨file, rfl, opened'⟩ := opened'
    have found : ∃ node, k.disk.live.binding parent.id name = some node.id ∧
        k.disk.live.inode node.id = some node ∧
        FvapiSpec.StoreNative.opens (modeOf mode) node.kind = true ∧
        k.descriptor file = none ∧ k' = { k with held := k.held ++ [⟨file, node.id, 0⟩] } := by
      simp only [replyOf, callOf, after, below, Option.bind_some] at inside
      split at inside
      · next node there =>
        obtain ⟨inode, binding, live⟩ := Option.bind_eq_some_iff.mp there
        have := (NativeKernel.inode_some live).2
        subst this
        split at inside
        · next allowed =>
          unfold FvapiSpec.StoreNative.opened at inside
          split at inside
          · cases inside
          · next free =>
            exact ⟨node, binding, live, allowed, by simpa using free,
              List.mem_singleton.mp inside⟩
        · cases inside
      · cases inside
    obtain ⟨node, binding, live, allowed, free, rfl⟩ := found
    have straight : Straight c := by rcases kind with rfl | rfl <;> trivial
    have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role')
      (before := m1) (m := after') (value := value) straight
    have table := (same_table same at'.table).opens apart free opened'
      (k' := { k with held := k.held ++ [⟨file, node.id, 0⟩] }) rfl rfl
    have now : At I after' { k with held := k.held ++ [⟨file, node.id, 0⟩] }
        (t ++ [⟨m1.nextDescription, file, slot, role, own path, node.id, 0, none, false⟩]) :=
      ⟨at'.whole, at'.holds, table⟩
    have kept : work after' = work m1 ∧ after'.program = m1.program := by
      unfold Fvapi.Store.Held.opened at opened'
      split at opened'
      · cases opened'
      · cases opened'; exact ⟨rfl, rfl⟩
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    exact next m2 _ file node binding live allowed
      ((work_plain (same2.trans settled.1)).trans (kept.1.trans (work_plain same)))
      (program2.trans (kept.2.trans program)) (now.same (same2.trans settled.1))
  · intro code refusal
    rcases there with sick' | ⟨node, binding, live, plain', allowed⟩
    · exact sick'
    simp only [callOf, Healthy, below, Option.bind_some, binding, live] at refusal
    exfalso
    cases mode with
    | directory => exact refusal.1 (by simpa [FvapiSpec.StoreNative.opens, modeOf] using allowed)
    | read => exact plain' refusal
    | lock =>
      rcases refusal with is | ⟨is, _⟩
      · exact plain' is
      · rw [is] at allowed
        cases allowed

theorem errno_same {call : FvapiSpec.StoreNative.Call} {k' : Kernel} {code : Nat}
    (close : ∀ file, call ≠ .close file) (sync : ∀ file, call ≠ .sync file)
    (write : ∀ file bytes, call ≠ .write file bytes)
    (inside : k' ∈ after k call (.errno code)) :
    k' = k ∨ FvapiSpec.StoreNative.renamed k call = some k' := by
  unfold after at inside
  split at inside
  · cases inside
  · exact absurd rfl (close _)
  · exact absurd rfl (close _)
  · exact absurd rfl (sync _)
  · exact absurd rfl (write _ _)
  · exact (List.mem_cons.mp inside).imp id fun changed => Option.mem_toList.mp changed
  all_goals first
    | cases inside
    | (rename_i h; cases h)

theorem renamed_honest {call : FvapiSpec.StoreNative.Call} {k' : Kernel}
    (changed : FvapiSpec.StoreNative.renamed k call = some k') : k'.honest = k.honest := by
  cases call <;> simp only [FvapiSpec.StoreNative.renamed, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at changed
  case makeDirectory => obtain ⟨_, _, rest⟩ := changed; split at rest <;> cases rest; rfl
  case createFile => obtain ⟨_, _, rest⟩ := changed; split at rest <;> cases rest; rfl
  case renameNew => obtain ⟨_, _, _, _, rest⟩ := changed; split at rest <;> cases rest; rfl
  case link => obtain ⟨_, _, _, _, rest⟩ := changed; split at rest <;> cases rest; rfl
  case unlink => obtain ⟨_, _, _, _, rest⟩ := changed; cases rest; rfl
  case replace => obtain ⟨_, _, _, _, rest⟩ := changed; split at rest <;> cases rest <;> rfl
  all_goals cases changed

/-- The reviewed text's kind of a node. -/
def specKind : Fvapi.Store.NodeKind → FvapiSpec.Store.NodeKind
  | .regular => .regular | .directory => .directory | .symlink => .symlink

/-- What `fstat` told of the store's root: its device. -/
def Device (t : List Open) (device : Nat) : Prop :=
  ∃ r facts, t.reverse.find? (·.path == own "$root") = some r ∧ r.facts = some facts ∧
    facts.device = device

theorem Device.same {t : List Open} {one other : Nat} (first : Device t one)
    (second : Device t other) : one = other := by
  obtain ⟨r, facts, found, told, is⟩ := first
  obtain ⟨r', facts', found', told', is'⟩ := second
  rw [found] at found'
  cases found'
  rw [told] at told'
  cases told'
  exact is.symm.trans is'

theorem Device.more {t : List Open} {device : Nat} (is : Device t device) {o : Open}
    (other : o.path ≠ "") : Device (t ++ [o]) device := by
  obtain ⟨r, facts, found, told, same⟩ := is
  refine ⟨r, facts, ?_, told, same⟩
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons,
    show (o.path == own "$root") = false by simpa [own] using other]
  exact found

/-- A node that passed a guard is on the root's file system, the root + its parent apart. -/
def Onside (t : List Open) (path : String) (device : Nat) : Prop :=
  path = "" ∨ path = "$parent" ∨ Device t device

/-- What a type guard reads of the latest descriptor. -/
private theorem guard_reads {m : MachineOf Held} {slot : String} {s : List Open} {o : Open}
    {facts : Files.Facts} (table : Table m k (s ++ [o])) (named : o.slot = slot)
    (told : o.facts = some facts) : ∃ d seen number, description m slot = .ok d ∧
      @World.facts Held (Held.world hash) m d = some ⟨seen, number, facts.size⟩ ∧
        specKind seen = kindOf facts.kind ∧
          (number = 1 ↔ Onside (s ++ [o]) o.path facts.device) := by
  obtain ⟨d, found, seen⟩ := table.slot (slot := slot) (o := o) (by simp [named])
  have id : d.id = o.id := by
    simp only [view, Open.view, Prod.mk.injEq] at seen
    exact seen.1
  have entry := table.entry o (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨seen', known, same⟩ : ∃ seen',
      @World.facts Held (Held.world hash) m d = some ⟨seen', if o.path = "" ∨
        o.path = "$parent" ∨ ((Held.holder m "$root").bind (Fvapi.Store.Held.told m)).any
          (·.device == facts.device) then 1 else 2, facts.size⟩ ∧
        specKind seen' = kindOf facts.kind := by
    show ∃ seen', Fvapi.Store.Held.facts m d = _ ∧ _
    unfold Fvapi.Store.Held.facts
    rw [show Fvapi.Store.Held.entry m d = some ⟨o.id, o.path, some facts⟩ by
      unfold Fvapi.Store.Held.entry; rw [id, entry, told]]
    exact ⟨_, rfl, by cases facts.kind <;> rfl⟩
  refine ⟨d, seen', _, found, known, same, ?_⟩
  have holders := table.holders "$root"
  constructor
  · intro one
    split at one
    · next own' =>
      rcases own' with root | parent | same'
      · exact .inl root
      · exact .inr (.inl parent)
      · refine .inr (.inr ?_)
        obtain ⟨f, is, same⟩ := (Option.any_eq_true _ _).mp same'
        obtain ⟨d', holder, told'⟩ := Option.bind_eq_some_iff.mp is
        rw [holder] at holders
        obtain ⟨r, latest, seen2⟩ := Option.map_eq_some_iff.mp holders.symm
        refine ⟨r, f, latest, ?_, by simpa using same⟩
        have entry' := table.entry r (List.mem_reverse.mp (List.mem_of_find?_eq_some latest))
        unfold Fvapi.Store.Held.told Fvapi.Store.Held.entry at told'
        rw [show d'.id = r.id from (congrArg Prod.fst seen2).symm, entry'] at told'
        exact told'
    · cases one
  · intro onside
    refine ite_eq_left ?_
    rcases onside with root | parent | ⟨r, f, latest, told', same'⟩
    · exact .inl root
    · exact .inr (.inl parent)
    · refine .inr (.inr ((Option.any_eq_true _ _).mpr ⟨f, ?_, by simpa using same'⟩))
      rw [latest] at holders
      obtain ⟨d', holder, seen2⟩ := Option.map_eq_some_iff.mp holders
      refine Option.bind_eq_some_iff.mpr ⟨d', holder, ?_⟩
      have entry' := table.entry r (List.mem_reverse.mp (List.mem_of_find?_eq_some latest))
      unfold Fvapi.Store.Held.told Fvapi.Store.Held.entry
      rw [show d'.id = r.id from congrArg Prod.fst seen2, entry']
      exact told'

/-- A type guard passed: the latest descriptor's facts tell the kind. -/
theorem guard_ran {m m' : MachineOf Held} {slot : String} {kind : Fvapi.Store.NodeKind}
    {s : List Open} {o : Open} {facts : Files.Facts} (table : Table m k (s ++ [o]))
    (named : o.slot = slot) (told : o.facts = some facts)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m (.guardType slot kind) =
      .ok m') : m' = m ∧ kindOf facts.kind = specKind kind ∧
        Onside (s ++ [o]) o.path facts.device := by
  obtain ⟨d, seen, number, found, known, same, one⟩ := guard_reads (hash := hash) table named told
  unfold Fvapi.Store.ModelIO.action at ran
  simp only [found] at ran
  dsimp only [bind, Except.bind, pure, Except.pure] at ran
  rw [known] at ran
  dsimp only at ran
  split at ran
  · cases ran
  · next right =>
    cases ran
    simp only [ne_eq, not_or, Decidable.not_not] at right
    exact ⟨rfl, by rw [← same, right.1], one.mp right.2⟩

/-- It passes where the node is what was asked for, on the root's file system. -/
theorem guard_runs {m : MachineOf Held} {slot : String} {kind : Fvapi.Store.NodeKind}
    {s : List Open} {o : Open} {facts : Files.Facts} {e : FailureOf Held}
    (table : Table m k (s ++ [o])) (named : o.slot = slot) (told : o.facts = some facts)
    (right : kindOf facts.kind = specKind kind) (onside : Onside (s ++ [o]) o.path facts.device) :
    @Fvapi.Store.ModelIO.action Held (Held.world hash) m (.guardType slot kind) ≠ .error e := by
  obtain ⟨d, seen, number, found, known, same, one⟩ := guard_reads (hash := hash) table named told
  intro broke
  unfold Fvapi.Store.ModelIO.action at broke
  simp only [found] at broke
  dsimp only [bind, Except.bind, pure, Except.pure] at broke
  rw [known] at broke
  dsimp only at broke
  have alike : seen = kind := by
    rw [right] at same
    cases seen <;> cases kind <;> first | rfl | cases same
  rw [ite_eq_right (by simp only [alike, one.mpr onside, ne_eq, not_true_eq_false, or_self,
    not_false_eq_true])] at broke
  cases broke

/-- The latest descriptor's facts, + its kind as asked. -/
theorem stat_keeps {slot : String} {kind : Fvapi.Store.NodeKind} {s : List Open} {o : Open}
    {node : FvapiSpec.Store.Inode} (closed : Kept I) (named : o.slot = slot)
    (there : k.node o.file = some node)
    (fits : sick ∨ node.kind = specKind kind ∧ ∀ facts : Files.Facts, facts.device = node.device →
      Onside (s ++ [{ o with facts := some facts }]) o.path facts.device) {m : MachineOf Held}
    (at' : At I m k (s ++ [o])) (head : m.program = .before (.stat slot kind) :: rest)
    (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held) (facts : Files.Facts), node.kind = specKind kind →
      facts.device = node.device → (node.kind = .regular → facts.size = node.bytes.length) →
      Onside (s ++ [{ o with facts := some facts }]) o.path facts.device →
      work m' = work m → m'.program = rest →
      At I m' k (s ++ [{ o with facts := some facts }]) → Keeps hash sick ask (Good I) done m' k) :
    Keeps hash sick ask (Good I) done m k := by
  obtain ⟨d, found, seen⟩ := at'.table.slot (slot := slot) (o := o) (by simp [named])
  have file : d.fd = o.file := by
    simp only [view, Open.view, Prod.mk.injEq] at seen
    exact seen.2.1
  refine steady_keeps (libc := .stat o.file) closed rfl (fun _ _ h => by cases h)
    (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) trivial ?_ (Quiet.quiet rfl) ?_ m trivial at' head first ?_ ?_
  · show (k.kind o.file).isSome
    unfold Kernel.kind
    rw [there]
    rfl
  · intro k' inside
    exact errno_steady (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      rfl inside
  · show ((description m slot).toOption.map fun found => Files.Call.stat found.fd) = _
    rw [found]
    exact congrArg (fun fd => some (Files.Call.stat fd)) file
  · intro m1 after' reply k' value id count role same program inside _ well took
    have told : ∃ facts, reply = .facts facts ∧ ∃ d', description m1 slot = .ok d' ∧
        after' = Fvapi.Store.Held.identified m1 d' facts := by
      cases reply with
      | facts facts =>
        refine ⟨facts, rfl, ?_⟩
        obtain ⟨d', there, is⟩ := Option.map_eq_some_iff.mp took
        cases is
        have there : (description m1 slot).toOption = some d' := there
        cases h : description m1 slot with
        | error _ => rw [h] at there; cases there
        | ok d'' => rw [h] at there; cases there; exact ⟨_, rfl, rfl⟩
      | errno code => exact absurd rfl (well code)
      | _ => cases took
    obtain ⟨facts, rfl, d', found', rfl⟩ := told
    have table1 := same_table same at'.table
    obtain ⟨d1, found1, seen1⟩ := table1.slot (slot := slot) (o := o) (by simp [named])
    rw [found'] at found1
    cases found1
    have table2 := table1.tells seen1 facts
    simp only [replyOf, callOf, after, there] at inside
    split at inside
    · next agrees =>
      have := List.mem_singleton.mp inside
      subst this
      have settled := settle_stat (hash := hash) (id := id) (count := count) (role := role)
        (before := m1) (m := Fvapi.Store.Held.identified m1 d' facts) (value := value)
        (slot := slot) (kind := kind)
      have now : At I (Fvapi.Store.Held.identified m1 d' facts) k'
          (s ++ [{ o with facts := some facts }]) := ⟨at'.whole, at'.holds, table2⟩
      obtain ⟨i, hook, program'⟩ := settled.2
      refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
      have same2 := same2.trans settled.1
      have table3 : Table { m2 with program := m1.program } k'
          (s ++ [{ o with facts := some facts }]) :=
        (now.same same2).table.keeps rfl rfl rfl rfl (now.same same2).table.buffers rfl rfl
      refine inner_keeps program2 (by simp) ⟨_, now.same same2⟩ ?_ ?_
      · intro _ e broke
        rcases fits with sick' | ⟨right, onside⟩
        · exact sick'
        · exact absurd broke (guard_runs (hash := hash) table3 named rfl (agrees.1.trans right)
            (onside facts agrees.2.1))
      · intro m3 ran
        obtain ⟨rfl, right, onside⟩ :=
          guard_ran (hash := hash) (facts := facts) table3 named rfl ran
        have kept : work (Fvapi.Store.Held.identified m1 d' facts) = work m1 := rfl
        refine next _ facts (agrees.1.symm.trans right)
          agrees.2.1 agrees.2.2 onside ?_ program ⟨at'.whole, at'.holds, table3⟩
        exact (work_plain (m' := m2) same2).trans (kept.trans (work_plain same))
    · cases inside

/-- The latest descriptor closed: gone whatever the kernel answers, an errno ends the run. -/
theorem close_keeps {slot : String} {s : List Open} {o : Open} (named : o.slot = slot)
    (away : o.latched = false) (there : (k.node o.file).isSome = true) {m : MachineOf Held}
    (at' : At I m k (s ++ [o])) (head : m.program = .before (.close slot) :: rest)
    (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held), work { m' with readBuffers := m.readBuffers } =
        work m → m'.program = rest →
      At I m' { k with
        held := k.held.filter fun h => h.file != o.file
        locked := k.locked.filter fun holder => holder != o.file } s →
      Keeps hash sick ask (Good I) done m' { k with
        held := k.held.filter fun h => h.file != o.file
        locked := k.locked.filter fun holder => holder != o.file }) :
    Keeps hash sick ask (Good I) done m k := by
  obtain ⟨d, found, seen⟩ := at'.table.slot (slot := slot) (o := o) (by simp [named])
  simp only [view, Open.view, Prod.mk.injEq] at seen
  have legal : Legal k (callOf (.close o.file)) := by
    show (k.kind o.file).isSome
    unfold Kernel.kind
    rw [Option.isSome_map]
    exact there
  refine call_keeps (libc := .close o.file) head rfl (fun m' same => ⟨_, at'.same same⟩) ?_ ?_
    (.inr (CrashServed.legal_served legal rfl)) ?_
  · show ((description m slot).toOption.map fun found => Files.Call.close found.fd) = _
    rw [found]
    exact congrArg (fun fd => some (Files.Call.close fd)) seen.2.1
  · exact ⟨legal, fun holds => absurd holds (at'.table.away
      (List.mem_append_right _ List.mem_cons_self) away), Closes.close _ _, .inl trivial⟩
  · intro m1 reply k' result id count role same program retries inside well took
    have table1 := same_table same at'.table
    have found1 : description m1 slot = .ok d := by
      rw [← found]
      exact same_of same (fun m => description m slot) fun _ => rfl
    have table2 := table1.closes_last (k' := { k with
        held := k.held.filter fun h => h.file != o.file
        locked := k.locked.filter fun holder => holder != o.file }) rfl rfl
    have now : At I (retireDescription m1 o.id) { k with
        held := k.held.filter fun h => h.file != o.file
        locked := k.locked.filter fun holder => holder != o.file } s :=
      ⟨at'.whole, at'.holds, table2⟩
    have held : (k.descriptor o.file).isNone = false := by
      have := at'.table.held o (List.mem_append_right _ List.mem_cons_self)
      rw [this]; rfl
    cases reply with
    | done =>
      have : result = .ok (retireDescription m1 o.id, 0) := by
        obtain ⟨d', is, same'⟩ := Option.map_eq_some_iff.mp took
        have is : (description m1 slot).toOption = some d' := is
        rw [found1] at is
        cases is
        rw [← same', seen.1]
      subst this
      simp only [replyOf, callOf, after, held, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at inside
      subst inside
      have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role)
        (before := m1) (m := retireDescription m1 o.id) (value := 0) (c := .close slot) trivial
      obtain ⟨i, hook, program'⟩ := settled.2
      refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
      refine next m2 ?_ (program2.trans program) (now.same (same2.trans settled.1))
      have left : plain { m2 with readBuffers := m.readBuffers } =
          { plain m2 with readBuffers := m.readBuffers } := rfl
      rw [show work { m2 with readBuffers := m.readBuffers } =
        work { plain m2 with readBuffers := m.readBuffers } from rfl, same2.trans settled.1]
      have := work_plain same
      rw [← this]
      have buffers : m.readBuffers = m1.readBuffers :=
        (same_of same MachineOf.readBuffers fun _ => rfl).symm
      rw [buffers]
      rfl
    | errno code =>
      cases code with
      | zero => cases took
      | succ code =>
      have : result = .error (.io (callName (.close slot)) (.errno (code + 1)) none) :=
        (Option.some.inj took).symm
      subst this
      simp only [replyOf, callOf, after, held, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at inside
      subst inside
      have first1 : m1.primaryError = none :=
        (same_of same MachineOf.primaryError fun _ => rfl).trans first
      have way := settle_failed (hash := hash) (id := id) (count := count) (role := role)
        (code := code + 1) (c := .close slot) rfl first1
      have retired : Fvapi.Store.ModelIO.closeFailed m1 (.close slot) =
          retireDescription m1 o.id := by
        have known : (description m1 slot).toOption = some d := by rw [found1]; rfl
        unfold Fvapi.Store.ModelIO.closeFailed
        dsimp only
        rw [known, ← seen.1]
      generalize @settle Held (Held.world hash) m1 (.close slot) id count role _ = s' at way ⊢
      cases way with
      | ends is after' =>
        exact ends_keeps (well.elim (fun h => h) fun h => h.elim) now
          (is.trans (by rw [retired])) after'
      | again _ once => cases once
      | existing is => cases is
      | taken is => cases is
      | reused is => cases is
    | _ => cases took

/-- A directory made below an open one, or there already: the next open tells what it is. -/
theorem mkdir_keeps {path role name : String} {folder : Nat} {parent : FvapiSpec.Store.Inode}
    (closed : Kept I) (below : k.folder folder = some parent) (inner : parent.id ≠ k.disk.parent)
    (guard : Guard I t parent.device)
    (component : FvapiSpec.StoreNative.Component name) (current : name ≠ "CURRENT")
    (lasting : ¬ Temporary name) {m : MachineOf Held} (at' : At I m k t)
    (head : m.program = .before (.mkdir path role false) :: rest)
    (first : m.primaryError = none)
    (asks : Held.request m (.mkdir path role false) = some (.makeDirectory folder name))
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), plain m' = plain m →
      m'.program = rest → k'.honest = k.honest → k'.held = k.held →
      sick ∨ (k.disk.live.binding parent.id name).isSome ∧ k' = k ∨
        k.disk.live.binding parent.id name = none ∧
          k' = FvapiSpec.StoreNative.made k parent name .directory → At I m' k' t →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  have careful : Careful k (.makeDirectory folder name) := ⟨current, fun other found => by
    rw [below] at found; cases found; exact inner⟩
  have goes : ∀ {k' : Kernel}, k' = k ∨
      FvapiSpec.StoreNative.renamed k (.makeDirectory folder name) = some k' →
      k'.honest = k.honest ∧ k'.held = k.held ∧ k'.locked = k.locked := by
    rintro k' (rfl | changed)
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨renamed_honest changed, renamed_held changed⟩
  have legal : Legal k (callOf (.makeDirectory folder name)) := ⟨by rw [below]; rfl, component⟩
  have made' : ∀ {k' : Kernel},
      FvapiSpec.StoreNative.renamed k (.makeDirectory folder name) = some k' →
      k.disk.live.binding parent.id name = none ∧
        k' = FvapiSpec.StoreNative.made k parent name .directory := by
    intro k' changed
    simp only [FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind, Option.bind_some]
      at changed
    split at changed
    · cases changed
    · next free => exact ⟨by simpa using free, (Option.some.inj changed).symm⟩
  refine call_keeps (libc := .makeDirectory folder name) head rfl
    (fun m' same => ⟨_, at'.same same⟩) asks ⟨legal,
      .inr ⟨guard.inner at' below inner rfl, guard.guarded at', lasting, current⟩, trivial,
      .inl careful⟩ (.inr (CrashServed.legal_served legal rfl)) ?_
  intro m1 reply k' result id count role' same program retries inside well took
  have kept := at'.kept closed careful inside
  cases reply with
  | done =>
    cases took
    have way := goes (.inr (Option.mem_toList.mp inside))
    have now : At I m1 k' t := ⟨kept.1, kept.2,
      (same_table same at'.table).keeps rfl rfl rfl rfl (same_table same at'.table).buffers
        way.2.1 way.2.2⟩
    have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role')
      (before := m1) (m := m1) (value := 0) (c := .mkdir path role false) trivial
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    exact next m2 k' ((same2.trans settled.1).trans same)
      (program2.trans program) way.1 way.2.1 (.inr (.inr (made' (Option.mem_toList.mp inside))))
      (now.same (same2.trans settled.1))
  | errno code =>
    cases code with
    | zero => cases took
    | succ code =>
    have : result = .error (.io (callName (.mkdir path role false)) (.errno (code + 1)) none) :=
      (Option.some.inj took).symm
    subst this
    have ways := errno_same (call := .makeDirectory folder name) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h) inside
    have way := goes ways
    have told : sick ∨ (k.disk.live.binding parent.id name).isSome ∧ k' = k ∨
        k.disk.live.binding parent.id name = none ∧
          k' = FvapiSpec.StoreNative.made k parent name .directory := by
      refine well.imp_right fun ⟨_, folder', is, bound⟩ => ?_
      rw [below] at is
      cases is
      refine .inl ⟨bound, ways.resolve_right fun changed => ?_⟩
      rw [(made' changed).1] at bound
      cases bound
    have now : At I m1 k' t := ⟨kept.1, kept.2,
      (same_table same at'.table).keeps rfl rfl rfl rfl (same_table same at'.table).buffers
        way.2.1 way.2.2⟩
    have first1 : m1.primaryError = none :=
      (same_of same MachineOf.primaryError fun _ => rfl).trans first
    have failed := settle_failed (hash := hash) (id := id) (count := count) (role := role')
      (code := code + 1) (c := .mkdir path role false) rfl first1
    generalize @settle Held (Held.world hash) m1 (.mkdir path role false) id count role' _ = s
      at failed ⊢
    cases failed with
    | ends is after' unknown =>
      refine ends_keeps ?_ now is after'
      exact well.elim (fun h => h) fun h => absurd ⟨h.1, rfl⟩ unknown
    | again _ once => cases once
    | existing _ _ is after' _ =>
      obtain ⟨i, hook, program'⟩ := after'
      refine hook_keeps hook program' ⟨_, now.same is⟩ fun m2 same2 program2 _ => ?_
      exact next m2 k' ((same2.trans is).trans same) (program2.trans program)
        way.1 way.2.1 told (now.same (same2.trans is))
    | taken is => cases is
    | reused is => cases is
  | _ => cases took

/-- A temporary name taken away. -/
theorem unlink_keeps {path role name : String} {folder : Nat} {parent : FvapiSpec.Store.Inode}
    (closed : Kept I) (below : k.folder folder = some parent) (inner : parent.id ≠ k.disk.parent)
    (guard : Guard I t parent.device)
    (temporary : Temporary name) (component : FvapiSpec.StoreNative.Component name)
    (mine : ∀ inode, k.disk.live.binding parent.id name = some inode → found.inode inode = none)
    (there : sick ∨ (k.disk.live.binding parent.id name).isSome) {m : MachineOf Held}
    (at' : At I m k t) (head : m.program = .before (.unlink path role) :: rest)
    (first : m.primaryError = none)
    (asks : Held.request m (.unlink path role) = some (.unlink folder name))
    (next : ∀ (m' : MachineOf Held) (k' : Kernel), plain m' = plain m →
      m'.program = rest → k'.honest = k.honest → k'.held = k.held →
      k'.disk = FvapiSpec.StoreNative.bound k.disk parent.id name none → At I m' k' t →
      Keeps hash sick (Mine found) (Good I) done m' k') :
    Keeps hash sick (Mine found) (Good I) done m k := by
  have careful : Careful k (.unlink folder name) := ⟨temporary, fun other found => by
    rw [below] at found; cases found; exact inner⟩
  have served : sick ∨ Served k (callOf (.unlink folder name)) := there.imp_right fun some' => by
    obtain ⟨inode, binding⟩ := Option.isSome_iff_exists.mp some'
    refine ⟨.done, { k with disk := FvapiSpec.StoreNative.bound k.disk parent.id name none }, ?_,
      trivial⟩
    simp only [replyOf, callOf, after, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
      Option.bind_some, binding]
    exact List.mem_singleton.mpr rfl
  refine call_keeps (libc := .unlink folder name) head rfl
    (fun m' same => ⟨_, at'.same same⟩) asks ⟨⟨by rw [below]; rfl, component⟩,
      ⟨guard.inner at' below inner rfl, guard.guarded at', temporary⟩, fun other inode is named =>
        by
        rw [below] at is; cases is; exact mine inode named, .inl careful⟩ served ?_
  intro m1 reply k' result id count role' same program retries inside well took
  have kept := at'.kept closed (call := .unlink folder name) careful inside
  cases reply with
  | done =>
    cases took
    have changed := Option.mem_toList.mp inside
    have held := renamed_held changed
    have gone : k'.disk = FvapiSpec.StoreNative.bound k.disk parent.id name none := by
      simp only [callOf, FvapiSpec.StoreNative.renamed, below, Option.bind_eq_bind,
        Option.bind_some] at changed
      obtain ⟨_, _, is⟩ := Option.bind_eq_some_iff.mp changed
      cases is
      rfl
    have now : At I m1 k' t := ⟨kept.1, kept.2,
      (same_table same at'.table).keeps rfl rfl rfl rfl (same_table same at'.table).buffers
        held.1 held.2⟩
    have settled := settle_straight (hash := hash) (id := id) (count := count) (role := role')
      (before := m1) (m := m1) (value := 0) (c := .unlink path role) trivial
    obtain ⟨i, hook, program'⟩ := settled.2
    refine hook_keeps hook program' ⟨_, now.same settled.1⟩ fun m2 same2 program2 _ => ?_
    exact next m2 k' ((same2.trans settled.1).trans same)
      (program2.trans program) (renamed_honest changed) held.1 gone
      (now.same (same2.trans settled.1))
  | errno code =>
    cases code with
    | zero => cases took
    | succ code =>
    have : result = .error (.io (callName (.unlink path role)) (.errno (code + 1)) none) :=
      (Option.some.inj took).symm
    subst this
    have now : At I m1 k' t := (at'.failed closed (call := .unlink folder name) careful
      (fun _ h => by cases h) inside).same same
    have first1 : m1.primaryError = none :=
      (same_of same MachineOf.primaryError fun _ => rfl).trans first
    have failed := settle_failed (hash := hash) (id := id) (count := count) (role := role')
      (code := code + 1) (c := .unlink path role) rfl first1
    generalize @settle Held (Held.world hash) m1 (.unlink path role) id count role' _ = s
      at failed ⊢
    cases failed with
    | ends is after' => exact ends_keeps (well.elim (fun h => h) fun h => h.elim) now is after'
    | again _ once => cases once
    | existing is => cases is
    | taken is => cases is
    | reused is => cases is
  | _ => cases took

end Descriptors

end FvapiProof.Store.CrashMoves
