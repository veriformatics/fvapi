import FvapiProof.Store.CrashDriver
import FvapiProof.Store.CrashWrite

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.emit Fvapi.Store.ModelIO.calls
  Fvapi.Store.ModelIO.updateCount Fvapi.Store.ModelIO.chunks Fvapi.Store.ModelIO.finishFile
    Fvapi.Store.ModelIO.publishFile
  Fvapi.Store.ModelIO.randomPurpose Fvapi.Store.ModelIO.callFailure
  Fvapi.Store.ModelIO.callProgress Fvapi.Store.ModelIO.closeFailed
  Fvapi.Store.ModelIO.retryable from Fvapi.Store.ModelIO
open private Fvapi.Store.Held.moved from Fvapi.Store.Held
open private Fvapi.Store.ModelWriter.dependencies Fvapi.Store.ModelWriter.generation
  Fvapi.Store.ModelWriter.current Fvapi.Store.ModelWriter.start Fvapi.Store.ModelWriter.calls
  Fvapi.Store.ModelWriter.namespaceDirectories from Fvapi.Store.ModelWriter

/-! U4B, B5: why a run of the store fails (contract `docs/contracts/U4B-native.md` § 4, O5). An
instruction fails for what the last answer said, closes apart: facts, bytes, an errno; none behind a
success (`Shaped`). So a run that fails does nothing but close descriptors behind the answer that
ended it, + none fails once it has installed what it was for. An answer that no run survives ends
this one (`fatal_ends`). -/
namespace FvapiProof.Store.CrashExcuse

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Reply served fatal after)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.NativeRun FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashDriver

section Heard

variable {heard : List (FvapiSpec.StoreNative.Call × Reply)}

/-- The last answer, closes apart, was no success. -/
def Excused (heard : List (FvapiSpec.StoreNative.Call × Reply)) : Prop :=
  ∃ closes earlier, heard = closes ++ earlier ∧ (∀ call ∈ closes, ∃ file, call.1 = .close file) ∧
    ∀ call ∈ earlier.head?, served call.2 = false

theorem excused_nil : Excused [] := ⟨[], [], rfl, by simp, by simp⟩

theorem Excused.close (excused : Excused heard) (file : Nat) (reply : Reply) :
    Excused ((.close file, reply) :: heard) := by
  obtain ⟨closes, earlier, rfl, only, last⟩ := excused
  refine ⟨(.close file, reply) :: closes, earlier, rfl, ?_, last⟩
  intro call inside
  rcases List.mem_cons.mp inside with rfl | inside
  · exact ⟨file, rfl⟩
  · exact only call inside

theorem excused_refused (call : FvapiSpec.StoreNative.Call) {reply : Reply}
    (refused : served reply = false) :
    Excused ((call, reply) :: heard) :=
  ⟨[], (call, reply) :: heard, rfl, by simp, by simp [refused]⟩

end Heard

/-! The programs. -/

/-- Whether what follows an instruction may fail, `b` = whether it may itself. -/
def Passes (b : Prop) : Instruction → Prop
  | .before c | .execute c _ _ _ => match c with
    | .stat _ _ | .read _ | .entropy _ | .random _ => True
    | .close _ => b
    | _ => False
  | .file _ | .fileBody _ | .buildFile _ | .getTemp _ _ _ | .tryTemp _ _ _ | .startupNext => False
  | .getRandom _ | .getInstance => True
  | _ => b

/-- What an instruction rests on: the excuse, where it may fail; no job tells that a root is
installed but CURRENT's. -/
def Needs (b : Prop) : Instruction → Prop
  | .abort _ | .guardType _ _ | .equalBytes _ _ | .captureCurrent | .captureObject _
  | .captureExport _ | .instanceReady | .startupNext | .cleanupEnd => b
  | .getTemp _ _ remaining => remaining = 0 → b
  | .file job | .fileBody job | .buildFile job =>
      ∀ published, job.purpose = .immutable published → "snapshot.installed" ∉ published
  | .before (.entropy _) | .execute (.entropy _) _ _ _ => False
  | _ => True

/-- It tells that something is done, no more. -/
def Telling : Instruction → Prop
  | .fileDone | .phase _ | .completion _ _ | .unkeyedCompletion _ => True
  | _ => False

/-- Behind it the root is installed. -/
def Installs : Instruction → Prop
  | .file job | .fileBody job | .buildFile job => ∃ g n i, job.purpose = .current g n i
  | .phase name => name = "snapshot.installed"
  | .adopt _ _ | .startupNext => True
  | _ => False

/-- A program whose instructions fail with an excuse alone + install last. -/
def Shaped (b : Prop) : List Instruction → Prop
  | [] => True
  | i :: rest => Needs b i ∧ (Installs i → ∀ j ∈ rest, Telling j) ∧ Shaped (Passes b i) rest

/-- Goal-directed split of an interpreter do-block into its exits. -/
local macro "exits" : tactic => `(tactic| (
  repeat' (first
    | (with_reducible apply yields_throw)
    | (with_reducible apply yields_error)
    | (with_reducible apply yields_pure)
    | (with_reducible apply yields_ok)
    | (with_reducible apply yields_bind; intro _ _)
    | split
    | (dsimp only))))

section Shapes

variable {b c : Prop} {xs ys : List Instruction}

theorem Passes.mono (wider : b → c) (i : Instruction) : Passes b i → Passes c i := by
  cases i
  case before call => cases call <;> first | exact id | exact wider
  case execute call _ n role => cases call <;> first | exact id | exact wider
  all_goals first | exact id | exact wider

theorem Needs.mono (wider : b → c) (i : Instruction) : Needs b i → Needs c i := by
  cases i
  case before call => cases call <;> exact id
  case execute call _ n role => cases call <;> exact id
  case getTemp parent role remaining => exact fun needs none => wider (needs none)
  all_goals first | exact id | exact wider

theorem Shaped.mono : ∀ {xs : List Instruction} {b c : Prop}, (b → c) → Shaped b xs → Shaped c xs
  | [], _, _, _, _ => trivial
  | i :: _, _, _, wider, ⟨needs, last, rest⟩ =>
    ⟨needs.mono wider i, last, rest.mono (Passes.mono wider i)⟩

/-- An instruction that never fails + installs nothing. -/
def Plain (i : Instruction) : Prop := Needs False i ∧ ¬ Installs i

theorem plain_phase {name : String} (other : name ≠ "snapshot.installed") : Plain (.phase name) :=
  ⟨trivial, other⟩

theorem shaped_plain (plain : ∀ i ∈ xs, Plain i) (rest : Shaped False ys) : Shaped b (xs ++ ys) :=
    by
  induction xs generalizing b with
  | nil => exact rest.mono False.elim
  | cons i xs ih =>
    exact ⟨(plain i List.mem_cons_self).1.mono False.elim i,
      fun installs => absurd installs (plain i List.mem_cons_self).2,
      ih fun j inside => plain j (List.mem_cons_of_mem _ inside)⟩

theorem plain_unless {p : Prop} [Decidable p] (plain : ∀ i ∈ xs, Plain i) :
    ∀ i ∈ (if p then [] else xs), Plain i := by
  split
  · exact fun _ inside => by cases inside
  · exact plain

theorem plain_chunks : ∀ (n : Nat) (bytes : Bytes), ∀ i ∈ Fvapi.Store.ModelIO.chunks n bytes,
    Plain i
  | 0, _, _, inside => by cases inside
  | n + 1, bytes, i, inside => by
    unfold Fvapi.Store.ModelIO.chunks at inside
    split at inside
    · cases inside
    · split at inside
      · rw [List.mem_singleton.mp inside]
        exact ⟨trivial, id⟩
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact ⟨trivial, id⟩
        · exact plain_chunks n _ i inside

theorem shaped_finish {job : FileJob} (rest : Shaped False ys) :
    Shaped b (Fvapi.Store.ModelIO.finishFile job ++ ys) := by
  refine shaped_plain (fun i inside => ?_) rest
  unfold Fvapi.Store.ModelIO.finishFile Fvapi.Store.ModelIO.calls at inside
  dsimp only at inside
  split at inside
  · simp only [List.nil_append, List.mem_singleton] at inside
    subst inside
    exact ⟨trivial, id⟩
  · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl <;> exact ⟨trivial, id⟩

theorem shaped_build {job : FileJob} {path : String}
    (own : ∀ published, job.purpose = .immutable published → "snapshot.installed" ∉ published)
    (last : (∃ g n i, job.purpose = .current g n i) → ∀ j ∈ ys, Telling j)
      (rest : Shaped False ys) :
    Shaped b (Fvapi.Store.ModelIO.publishFile job path ++ ys) := by
  unfold Fvapi.Store.ModelIO.publishFile
  cases purpose : job.purpose with
  | immutable published =>
    dsimp only
    rw [List.append_assoc]
    refine shaped_plain (fun i inside => ?_) (shaped_finish rest)
    simp only [Fvapi.Store.ModelIO.calls, List.mem_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at inside
    rcases inside with ((rfl | rfl | rfl) | inside) | ⟨name, inside, rfl⟩
    · exact ⟨trivial, id⟩
    · exact ⟨trivial, id⟩
    · exact ⟨trivial, id⟩
    · split at inside
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
        subst inside
        exact ⟨trivial, id⟩
      · cases inside
    · exact ⟨trivial, fun same => own published purpose (same ▸ inside)⟩
  | current generation number initial =>
    have last := last ⟨generation, number, initial, purpose⟩
    have done : Shaped False (.phase "snapshot.installed" :: .fileDone :: ys) :=
      ⟨trivial, fun _ j inside => by
        rcases List.mem_cons.mp inside with rfl | inside
        · trivial
        · exact last j inside, trivial, fun h => h.elim, rest⟩
    have few : ∀ {xs : List Instruction}, (xs.all fun i => match i with
        | .phase name => name != "snapshot.installed"
        | .before (.entropy _) => false
        | .before _ | .sealRoot | .initialize _ _ => true
        | _ => false) = true → ∀ i ∈ xs, Plain i := by
      intro xs all i inside
      have := List.all_eq_true.mp all i inside
      cases i
      case phase name => exact plain_phase (by simpa using this)
      case before call =>
        cases call
        case entropy => cases this
        all_goals exact ⟨trivial, id⟩
      case sealRoot => exact ⟨trivial, id⟩
      case «initialize» => exact ⟨trivial, id⟩
      all_goals cases this
    cases initial
    · exact (shaped_plain (xs := [.phase "current.written", .before (.syncFile "file"),
        .phase "current.synced", .before (.close "file"), .phase "current.closed",
        .before (.replaceCurrent path generation number), .phase "current.replaced",
        .before (.syncDirectory "$root" "root"), .sealRoot, .phase "root.synced"]) (few rfl) done :)
    · by_cases mode : job.mode = .linkUnlink
      · have := shaped_plain (b := b) (xs := [.phase "current.written", .before (.syncFile "file"),
          .phase "current.synced", .before (.close "file"), .phase "current.closed",
          .before (.publish path "CURRENT" "current_temp" job.mode),
          .before (.unlink path "current_temp"), .phase "init.current_published",
          .before (.syncDirectory "$root" "root"), .before (.syncDirectory "$parent" "root_parent"),
          .initialize generation number, .phase "init.root_durable"]) (few rfl) done
        simpa only [mode, Fvapi.Store.ModelIO.calls, List.map_cons, List.map_nil, ↓reduceIte,
          List.cons_append, List.nil_append, List.append_assoc] using this
      · have := shaped_plain (b := b) (xs := [.phase "current.written", .before (.syncFile "file"),
          .phase "current.synced", .before (.close "file"), .phase "current.closed",
          .before (.publish path "CURRENT" "current_temp" job.mode),
            .phase "init.current_published",
          .before (.syncDirectory "$root" "root"), .before (.syncDirectory "$parent" "root_parent"),
          .initialize generation number, .phase "init.root_durable"]) (few rfl) done
        simpa only [mode, Fvapi.Store.ModelIO.calls, List.map_cons, List.map_nil, ↓reduceIte,
          List.cons_append, List.nil_append, List.append_assoc] using this

/-! One turn. -/

variable {hash : Hash} {m m' : MachineOf Held}

/-- What fails has its excuse, + nothing fails behind an installed root. -/
structure Shapely (b : Prop) (m : MachineOf Held) : Prop where
  shaped : Shaped b m.program
  last : m.installed = true → ∀ i ∈ m.program, Telling i

theorem action_shapely {i : Instruction} {rest : List Instruction}
    (unseen : m.persistence.observed = false) (other : ∀ c id n role, i ≠ .execute c id n role)
    (head : m.program = i :: rest) (shapely : Shapely b m)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i =
      .ok m') : Shapely b m' := by
  letI := Held.world hash
  obtain ⟨shaped, last⟩ := shapely
  rw [head] at shaped last
  obtain ⟨needs, installs, shaped⟩ := shaped
  have quiet : ∀ (s : MachineOf Held) (hook role : String) (event : Unit → Fvapi.Json.Value),
      s.persistence.observed = false → Shapely b s →
      Yields (Shapely b) (@Fvapi.Store.ModelIO.emit Held (Held.world hash) s hook role event) := by
    intro s hook role event unseen here
    rw [emit_unseen unseen]
    exact here
  refine yields_of (post := Shapely b) ?_ ran
  have idle : ¬ Telling i → m.installed = true → False := fun not is =>
    not (last is i List.mem_cons_self)
  cases i
  case execute c id n role => exact absurd rfl (other c id n role)
  case «initialize» => exact ⟨shaped, fun is => (idle id is).elim⟩
  case adopt => exact ⟨shaped, fun _ => installs trivial⟩
  case sealRoot => exact ⟨shaped, fun is => (idle id is).elim⟩
  case file job =>
    unfold Fvapi.Store.ModelIO.action
    refine yields_ok ⟨?_, fun is => (idle id is).elim⟩
    dsimp only
    rw [List.append_assoc]
    refine shaped_plain (fun i inside => ?_) ⟨needs, installs, shaped⟩
    split at inside
    · cases inside
    · simp only [Fvapi.Store.ModelIO.calls, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl <;> exact ⟨trivial, id⟩
  case fileBody job =>
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    have made : Shapely b { m with
        activeJob := some job
        currentTemp := none
        program := .getTemp (parentPath job.path) job.role 8 :: .buildFile job :: rest } :=
      ⟨⟨fun none => absurd none (by decide), fun h => h.elim, needs, installs, shaped⟩,
        fun is => (idle id is).elim⟩
    split
    · rw [ite_eq_right (by exact Bool.false_ne_true)]
      exact made
    · rw [ite_eq_right (by exact Bool.false_ne_true)]
      exact made
  case buildFile job =>
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    exits
    refine ⟨?_, fun is => (idle id is).elim⟩
    dsimp only
    rw [List.append_assoc, List.append_assoc]
    refine shaped_plain (fun i inside => ?_) (shaped_plain (plain_chunks _ _)
      (shaped_build needs installs shaped))
    simp only [Fvapi.Store.ModelIO.calls, List.map_cons, List.map_nil, List.mem_singleton] at inside
    subst inside
    exact ⟨trivial, id⟩
  case before call =>
    unfold Fvapi.Store.ModelIO.action
    refine quiet _ _ _ _ unseen ⟨⟨?_, ?_, ?_⟩, fun is => (idle id is).elim⟩
    · cases call <;> exact needs
    · exact fun h => h.elim
    · cases call <;> exact shaped
  case phase name =>
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    by_cases is : name = "snapshot.installed"
    · rw [ite_eq_left is]
      exact quiet _ _ _ _ unseen ⟨shaped, fun _ => installs is⟩
    · rw [ite_eq_right is]
      exact quiet _ _ _ _ unseen ⟨shaped, fun there j inside =>
        last there j (List.mem_cons_of_mem _ inside)⟩
  case startupNext =>
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    split
    · split
      · -- One object more.
        refine yields_pure ⟨?_, fun is => (idle id is).elim⟩
        dsimp only
        have read : ∀ {ys : List Instruction} {path parent role : String} {key : ObjectKey},
            Shaped True ys → Shaped False (.before (.openDirectory parent "read_shard" role) ::
              .before (.stat "read_shard" .directory) ::
              .before (.openRead path "selected" "object_final") ::
              .before (.stat "selected" .regular) :: .before (.read "selected") ::
              .captureObject key :: .before (.close "selected") :: .before (.close "read_shard") ::
              ys) := fun rest =>
          ⟨trivial, fun h => h.elim, trivial, fun h => h.elim, trivial, fun h => h.elim,
            trivial, fun h => h.elim, trivial, fun h => h.elim, trivial, fun h => h.elim,
            trivial, fun h => h.elim, trivial, fun h => h.elim, rest⟩
        simp only [List.append_assoc]
        refine shaped_plain (plain_unless fun i inside => ?_)
          (read (ys := .startupNext :: rest) ⟨trivial, installs, shaped⟩)
        simp only [Fvapi.Store.ModelIO.calls, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl <;> exact ⟨trivial, id⟩
      · split
        · exact yields_throw _
        · have tail : ∀ g n, Shaped False (.phase "open.validated" ::
              .before (.syncDirectory "$root" "root") :: .adopt g n :: .phase "open.adopted" ::
                rest) := fun g n =>
            ⟨trivial, (plain_phase (by decide)).2.elim, trivial, fun h => h.elim, trivial,
              fun _ j inside => by
                rcases List.mem_cons.mp inside with rfl | inside
                · trivial
                · exact installs trivial j inside,
              trivial, (plain_phase (by decide)).2.elim, shaped⟩
          refine yields_pure ⟨?_, fun is => (idle id is).elim⟩
          dsimp only
          rw [List.append_assoc]
          refine shaped_plain (fun i inside => ?_) (tail _ _)
          obtain ⟨name, _, inside⟩ := List.mem_flatMap.mp inside
          simp only [Fvapi.Store.ModelIO.calls, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl <;> exact ⟨trivial, id⟩
    · exact yields_throw _
  all_goals
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    exits
  all_goals first
    | (exact ⟨shaped, fun is j inside => last is j (List.mem_cons_of_mem _ inside)⟩)
    | (exact ⟨shaped, fun is => (idle id is).elim⟩)
    | (exact ⟨⟨trivial, fun h => h.elim, trivial, fun h => h.elim, shaped⟩,
        fun is => (idle id is).elim⟩)
    | (exact quiet _ _ _ _ unseen ⟨shaped, fun is j inside =>
        last is j (List.mem_cons_of_mem _ inside)⟩)
    | (exact quiet _ _ _ _ unseen ⟨shaped, fun is => (idle id is).elim⟩)

theorem shaped_hook {i : Instruction} (hook : Hook i) (rest : Shaped b ys) : Shaped b (i :: ys) :=
    by
  cases hook with
  | after => exact ⟨trivial, fun h => h.elim, rest⟩
  | afterError => exact ⟨trivial, fun h => h.elim, rest⟩
  | phase other => exact ⟨trivial, fun h => absurd h other, rest⟩

theorem shaped_then {program : List Instruction} (after' : Then m program)
    (rest : Shaped b program) : Shaped b m.program := by
  obtain ⟨i, hook, is⟩ := after'
  rw [is]
  exact shaped_hook hook rest

/-- What an answered draw leaves to do. -/
theorem random_shape {purpose : EntropyPurpose} {id count : Nat} {role : String}
    {result : Except RuntimeError (MachineOf Held × Nat)} (unseen : m.persistence.observed = false)
    (kept : ∀ s value, result = .ok (s, value) → s.persistence.observed = false ∧
      s.program = m.program) :
    ∃ next, Then (@settle Held (Held.world hash) m (.random purpose) id count role result) next ∧
      (next = m.program ∨ next = .before (.random purpose) :: m.program ∨
        ∃ error, next = [.abort error]) := by
  letI := Held.world hash
  cases result with
  | error failure =>
    show ∃ next, Then (Fvapi.Store.ModelIO.callFailure m (.random purpose) id count role failure)
      next ∧ _
    unfold Fvapi.Store.ModelIO.callFailure
    simp only [count_unseen unseen, Id.run, pure, Fvapi.Store.ModelIO.closeFailed]
    repeat' split
    all_goals
      refine ⟨_, ⟨_, .afterError, rfl⟩, ?_⟩
      first
        | exact .inl rfl
        | exact .inr (.inl rfl)
        | exact .inr (.inr ⟨_, rfl⟩)
  | ok pair =>
    obtain ⟨s, value⟩ := pair
    obtain ⟨unseen, same⟩ := kept s value rfl
    show ∃ next, Then (Fvapi.Store.ModelIO.callProgress (@Fvapi.Store.ModelIO.updateCount Held
      (Held.world hash) s (callName (.random purpose)) role (some true)) (.random purpose) id count
        role value) next ∧ _
    rw [count_unseen unseen, ← same]
    unfold Fvapi.Store.ModelIO.callProgress
    simp only [Id.run, pure]
    repeat' split
    all_goals
      refine ⟨_, ⟨_, .after, rfl⟩, ?_⟩
      first
        | exact .inl rfl
        | exact .inr (.inl rfl)
        | exact .inr (.inr ⟨_, rfl⟩)

/-- An object that is there already is read in place of the one just written. -/
theorem shaped_reuse {target source role : String} {bytes : Bytes} {mode : NamespaceMode}
    (rest : Shaped False ys) : Shaped b (Fvapi.Store.ModelIO.calls
      [.openRead target "existing" "reused_orphan", .stat "existing" .regular, .read "existing"] ++
        [.equalBytes target bytes] ++
        Fvapi.Store.ModelIO.calls [.syncFile "existing", .close "existing"] ++
        (if mode = .renameNoReplace then Fvapi.Store.ModelIO.calls [.unlink source role] else []) ++
          ys) := by
  have : Shaped False ((if mode = .renameNoReplace then
      Fvapi.Store.ModelIO.calls [.unlink source role] else []) ++ ys) := by
    refine shaped_plain (fun i inside => ?_) rest
    split at inside
    · rw [List.mem_singleton.mp inside]
      exact ⟨trivial, id⟩
    · cases inside
  simp only [List.append_assoc]
  exact ⟨trivial, fun h => h.elim, trivial, fun h => h.elim, trivial, fun h => h.elim, trivial,
    fun h => h.elim, trivial, fun h => h.elim, trivial, fun h => h.elim, this⟩

/-- One answered call: what follows may fail if the answer was no success; behind a close as before.
-/
theorem call_shapely {b' : Prop} {root : Files.RootPath} {c : ModelIO.Call} {id n : Nat}
    {role : String} {rest : List Instruction} {fault : Option ModelFaults.Result}
    {libc : Files.Call} {reply : Files.Reply}
    {result : Except RuntimeError (MachineOf Held × Nat)} {s : MachineOf Held}
    (steady : Steady root m) (first : m.primaryError = none)
    (head : m.program = .execute c id n role :: rest) (shapely : Shapely b m)
    (issued : @issue Held (Held.world hash) { m with program := rest } c role = .ok (s, fault))
    (asks : Held.request s c = some libc) (took : Held.take s c reply = some result)
    (refused : served (replyOf reply) = false → b')
    (closed : (∃ file, callOf libc = .close file) → b → b') :
    Shapely b' (@settle Held (Held.world hash) s c id n role result) := by
  letI := Held.world hash
  obtain ⟨same, left, -⟩ := issue_lasting (steady.program _) issued
  have program : s.program = rest := left
  clear left
  have steady1 : Steady root s := (steady.program _).with same
  have still : m.installed = false := by
    cases is : m.installed
    · rfl
    · exact (shapely.last is (.execute c id n role) (by rw [head]; exact List.mem_cons_self)).elim
  have kept : ∀ s' v, result = .ok (s', v) → lasting s' = lasting s ∧ s'.program = s.program :=
    fun s' v is => take_lasting (took.trans (congrArg some is))
  have settled := settle_lasting (hash := hash) (c := c) (id := id) (count := n) (role := role)
    steady1 fun s' v is => (kept s' v is).1
  simp only [lasting, Prod.mk.injEq, true_and] at settled same
  have first1 : s.primaryError = none := same.2.2.1.trans first
  have idle := settled.2.2.2.2.2.trans (same.2.2.2.2.trans still)
  refine ⟨?_, fun is => by rw [idle] at is; cases is⟩
  have shaped := shapely.shaped
  rw [head] at shaped
  obtain ⟨needs, -, shaped⟩ := shaped
  by_cases random : ∃ purpose, c = .random purpose
  · obtain ⟨purpose, rfl⟩ := random
    have excuse : b' := refused (by cases reply <;> first | rfl | cases took)
    obtain ⟨next, after', ways⟩ := random_shape (hash := hash) (purpose := purpose) (id := id)
      (count := n) (role := role) steady1.unseen fun s' v is => by
        have := kept s' v is
        simp only [lasting, Prod.mk.injEq] at this
        exact ⟨this.1.1.2.1.trans steady1.unseen, this.2⟩
    refine shaped_then after' ?_
    rw [program] at ways
    rcases ways with rfl | rfl | ⟨e, rfl⟩
    · exact shaped.mono fun _ => excuse
    · exact ⟨trivial, fun h => h.elim, shaped⟩
    · exact ⟨excuse, fun h => h.elim, trivial⟩
  have calm : Fvapi.Store.ModelIO.randomPurpose c = none := by
    cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ random | exact needs.elim
  rcases CrashMoves.take_ways calm took with ⟨code, rfl, some', rfl⟩ | ⟨well, s', v, rfl⟩
  · have excuse : b' := refused rfl
    have failed := settle_failed (hash := hash) (id := id) (count := n) (role := role)
      (code := code)
      calm first1
    generalize @settle Held (Held.world hash) s c id n role _ = m' at failed ⊢
    cases failed with
    | ends _ after' => exact shaped_then after' ⟨excuse, fun h => h.elim, trivial⟩
    | again _ _ _ _ after' _ =>
      refine shaped_then after' ?_
      rw [program]
      cases c <;> first
        | (exact needs.elim)
        | (exact ⟨trivial, fun h => h.elim, shaped⟩)
        | (exact ⟨trivial, fun h => h.elim, shaped.mono fun _ => excuse⟩)
    | existing is _ _ after' _ =>
      subst is
      exact shaped_then after' (by rw [program]; exact shaped.mono False.elim)
    | taken is _ _ _ _ after' _ =>
      subst is
      refine shaped_then after' ⟨fun _ => excuse, fun h => h.elim, ?_⟩
      rw [program]
      split
      · exact shaped.2.2
      · exact shaped
    | reused is _ _ _ _ after' _ =>
      subst is
      refine shaped_then after' ?_
      rw [program]
      exact shaped_reuse shaped
  · have program' : s'.program = rest := (kept s' v rfl).2.trans program
    cases c
    case entropy => exact needs.elim
    case random purpose => exact absurd ⟨purpose, rfl⟩ random
    case stat slot kind =>
      have excuse : b' := refused (by cases reply <;> first | rfl | cases took)
      refine shaped_then (settle_stat (hash := hash)).2 ⟨excuse, fun h => h.elim, ?_⟩
      rw [program']
      exact shaped.mono fun _ => excuse
    case read slot =>
      have excuse : b' := refused (by cases reply <;> first | rfl | cases took)
      refine shaped_then (settle_read (hash := hash)).2 ?_
      rw [program']
      split
      · exact ⟨trivial, fun h => h.elim, shaped⟩
      · exact shaped.mono fun _ => excuse
    case write slot bytes =>
      refine shaped_then (settle_write (hash := hash)).2 ?_
      rw [program']
      split
      · next stuck =>
        have excuse : b' := by
          cases reply with
          | errno code => exact absurd rfl (well code)
          | wrote count =>
            obtain ⟨found, _, took⟩ := Option.bind_eq_some_iff.mp took
            split at took
            · cases took
            · cases took
              exact refused (by simp [replyOf, served, stuck.1])
          | _ => cases took
        exact ⟨excuse, fun h => h.elim, trivial⟩
      · split
        · exact ⟨trivial, fun h => h.elim, shaped⟩
        · exact shaped.mono False.elim
    case close slot =>
      refine shaped_then (settle_straight (hash := hash) (c := .close slot) trivial).2 ?_
      rw [program']
      refine shaped.mono (closed ?_)
      obtain ⟨found, _, rfl⟩ := Option.map_eq_some_iff.mp asks
      exact ⟨found.fd, rfl⟩
    all_goals
      refine shaped_then (settle_straight (hash := hash) (by exact trivial)).2 ?_
      rw [program']
      exact shaped.mono False.elim

theorem _root_.FvapiProof.Store.CrashDriver.Inner.shapely {root : Files.RootPath}
    (inner : Inner hash m m') (steady : Steady root m) (shapely : Shapely b m) : Shapely b m' := by
  induction inner with
  | refl => exact shapely
  | step going head other ran _ ih =>
    exact ih ((steady.program _).with (action_lasting (by exact steady.unseen) other ran))
      (action_shapely (by exact steady.unseen) other head shapely ran)

theorem fails_all {ε α : Type} {post : ε → Prop} (all : ∀ e, post e) :
    ∀ x : Except ε α, Fails post x
  | .ok _ => trivial
  | .error e => all e

/-- An instruction that fails has its excuse, + nothing is installed yet. -/
theorem breaks_excused {i : Instruction} {rest : List Instruction} {e : RuntimeError}
    (unseen : m.persistence.observed = false) (other : ∀ c id n role, i ≠ .execute c id n role)
    (head : m.program = i :: rest) (shapely : Shapely b m)
    (broke : @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i =
      .error (.operation e m')) : b ∧ m.installed = false := by
  letI := Held.world hash
  suffices all : Fails (fun f => ∀ e m', f = .operation e m' → b ∧ ¬ Telling i)
      (@Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i) by
    rw [broke] at all
    obtain ⟨excuse, not⟩ := all _ _ rfl
    refine ⟨excuse, ?_⟩
    cases is : m.installed
    · rfl
    · exact absurd (shapely.last is i (by rw [head]; exact List.mem_cons_self)) not
  have needs := shapely.shaped
  rw [head] at needs
  have needs := needs.1
  have quiet : ∀ (post : FailureOf Held → Prop) (s : MachineOf Held) (hook role : String)
      (event : Unit → Fvapi.Json.Value), s.persistence.observed = false →
      Fails post (@Fvapi.Store.ModelIO.emit Held (Held.world hash) s hook role event) := by
    intro post s hook role event unseen
    rw [emit_unseen unseen]
    trivial
  cases i
  case execute => exact absurd rfl (other _ _ _ _)
  case «initialize» => exact (trivial : True)
  case adopt => exact (trivial : True)
  case sealRoot => exact (trivial : True)
  case abort | guardType | equalBytes | captureCurrent | captureObject | captureExport |
      instanceReady | startupNext | cleanupEnd =>
    exact fails_all (fun _ _ _ _ => ⟨needs, id⟩) _
  case getTemp parent role remaining =>
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    split
    · next none => exact fails_throw fun _ _ _ => ⟨needs none, id⟩
    · exact fails_pure _
  all_goals
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    repeat' (first
      | (with_reducible apply fails_throw; intro _ _ same; cases same)
      | (with_reducible apply fails_pure)
      | (with_reducible apply fails_bind)
      | (intro _ _)
      | split
      | (dsimp only))
  all_goals exact quiet _ _ _ _ _ unseen

/-- An answer that no run survives ends this one. -/
theorem fatal_ends {k : Kernel} {c : ModelIO.Call} {id n : Nat} {role : String} {libc : Files.Call}
    {reply : Files.Reply} {result : Except RuntimeError (MachineOf Held × Nat)}
    (first : m.primaryError = none) (asks : Held.request m c = some libc)
    (legal : FvapiSpec.StoreNative.Legal k (callOf libc)) (took : Held.take m c reply = some result)
    (fatal' : fatal (callOf libc) (replyOf reply) = true) :
    ∃ e, Then (@settle Held (Held.world hash) m c id n role result) [.abort e] := by
  have calm : Fvapi.Store.ModelIO.randomPurpose c = none := by
    cases c <;> first | rfl | (cases asks; cases fatal')
  rcases CrashMoves.take_ways calm took with ⟨code, rfl, some', rfl⟩ | ⟨well, s', v, rfl⟩
  · have failed := settle_failed (hash := hash) (id := id) (count := n) (role := role)
      (code := code)
      calm first
    generalize @settle Held (Held.world hash) m c id n role _ = m' at failed ⊢
    cases failed with
    | ends _ after' => exact ⟨_, after'⟩
    | again four once _ _ _ _ =>
      subst four
      cases c <;> first
        | (cases once; done)
        | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks; cases fatal')
        | (cases asks; cases fatal')
        | (simp only [Held.request] at asks
           split at asks
           · cases asks; cases fatal'
           · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks; cases fatal')
    | existing is there _ _ _ =>
      subst is there
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks
      cases fatal'
    | taken is there _ _ _ _ _ =>
      subst is there
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks
      cases fatal'
    | reused is there _ _ _ _ _ =>
      subst is there
      simp only [Held.request, Option.bind_eq_bind, Option.bind_eq_some_iff] at asks
      obtain ⟨_, _, _, _, asks⟩ := asks
      split at asks
      · cases asks
      · cases asks
        split at fatal' <;> cases fatal'
  · cases reply with
    | errno code => exact absurd rfl (well code)
    | wrote count =>
      -- A write that took nothing.
      cases c
      case write slot bytes =>
        obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp asks
        have none : count = 0 := by simpa [callOf, replyOf, fatal] using fatal'
        subst none
        obtain ⟨found, _, took⟩ := Option.bind_eq_some_iff.mp took
        rw [ite_eq_right (Nat.not_lt_zero _)] at took
        simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at took
        obtain ⟨rfl, rfl⟩ := took
        have settled := (settle_write (hash := hash) (before := m) (id := id) (count := n)
          (role := role) (slot := slot) (bytes := bytes) (value := 0)
          (m := Fvapi.Store.Held.moved m found 0)).2
        have full : ¬ bytes.isEmpty = true := by
          intro empty
          have some' : 0 < (Fvapi.Store.run bytes 0 1073741824).data.toList.length := legal.2.1
          have none : bytes.data.toList = [] := by
            have : bytes.size = 0 := by simpa [ByteArray.isEmpty] using empty
            exact List.eq_nil_of_length_eq_zero this
          rw [CrashWrite.run_toList, none] at some'
          cases some'
        rw [ite_eq_left ⟨rfl, full⟩] at settled
        exact ⟨_, settled⟩
      all_goals cases took
    | _ =>
      generalize callOf libc = call at fatal'
      cases call <;> cases fatal'

/-! The programs a run starts with. -/

theorem few_plain {xs : List Instruction} (all : (xs.all fun i => match i with
    | .phase name => name != "snapshot.installed"
    | .before (.entropy _) => false
    | .file job => match job.purpose with
      | .immutable published => !published.contains "snapshot.installed"
      | _ => false
    | .before _ | .sealRoot | .initialize _ _ | .completion _ _ | .unkeyedCompletion _ => true
    | _ => false) = true) : ∀ i ∈ xs, Plain i := by
  intro i inside
  have := List.all_eq_true.mp all i inside
  cases i
  case phase name => exact plain_phase (by simpa using this)
  case before call =>
    cases call
    case entropy => cases this
    all_goals exact ⟨trivial, id⟩
  case file job =>
    cases purpose : job.purpose with
    | current generation number initial => simp [purpose] at this
    | immutable published =>
      simp only [purpose, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
        decide_eq_false_iff_not] at this
      refine ⟨fun _ is => ?_, fun ⟨_, _, _, is⟩ => ?_⟩
      · rw [purpose] at is
        cases is
        exact this
      · rw [purpose] at is
        cases is
  case sealRoot => exact ⟨trivial, id⟩
  case «initialize» => exact ⟨trivial, id⟩
  case completion => exact ⟨trivial, id⟩
  case unkeyedCompletion => exact ⟨trivial, id⟩
  all_goals cases this

theorem shaped_opening (m : MachineOf Held) (limits : Limits) :
    Shaped b (.getInstance :: (Fvapi.Store.ModelWriter.opening m limits).program) :=
    ⟨trivial, fun h => h.elim, trivial, fun h => h.elim, trivial, fun h => h.elim, trivial, fun h
    => h.elim, trivial, fun h => h.elim, trivial, fun h => h.elim, trivial, fun h => h.elim,
    trivial, fun h => h.elim, trivial, fun h => h.elim, trivial, fun h => h.elim, trivial, fun h
    => h.elim, trivial, fun h => h.elim, trivial, fun h => h.elim, trivial, fun _ _ inside =>
    (nomatch inside), trivial⟩

theorem shaped_instance {xs : List Instruction} (rest : Shaped False xs) :
    Shaped b (.getInstance :: xs) :=
  ⟨trivial, fun h => h.elim, rest.mono False.elim⟩

theorem plain_objects {mode : NamespaceMode} {items : List CacheEntry} :
    ∀ i ∈ items.map fun item => Instruction.file ⟨objectPath item.key, item.bytes, "object_temp",
      mode, .immutable []⟩, Plain i := by
  intro i inside
  obtain ⟨item, _, rfl⟩ := List.mem_map.mp inside
  exact few_plain (xs := [_]) rfl _ (List.mem_singleton.mpr rfl)

/-- The objects of a root, its generation + CURRENT: what tells of them comes last. -/
theorem shaped_writes {mode : NamespaceMode} {root : SealedRoot} {initial : Bool}
    {more : List Instruction} {record : Bytes}
    (stored : root.data.observe (objectKey (.record root.reference)) = .bytes record)
    (telling : ∀ i ∈ ys, Telling i) (rest : Shaped False ys) (more' : ∀ i ∈ more, Plain i) :
    Shaped b (Fvapi.Store.ModelWriter.dependencies mode root initial ++ (more ++
      (Fvapi.Store.ModelWriter.generation mode root ++
        (Fvapi.Store.ModelWriter.current mode root initial :: ys)))) := by
  have current : Shaped False (Fvapi.Store.ModelWriter.current mode root initial :: ys) :=
    ⟨fun _ is => (by cases is), fun _ => telling, rest⟩
  refine shaped_plain (fun i inside => ?_) (shaped_plain more' (shaped_plain ?_ current))
  · unfold Fvapi.Store.ModelWriter.dependencies at inside
    rcases List.mem_append.mp inside with inside | inside
    · rcases List.mem_append.mp inside with inside | inside
      · exact plain_objects i inside
      · exact few_plain rfl i inside
    · split at inside
      · exact few_plain rfl i inside
      · cases inside
  · unfold Fvapi.Store.ModelWriter.generation
    dsimp only
    rw [stored]
    exact few_plain rfl

theorem shaped_initialization (m : MachineOf Held) {mode : NamespaceMode} {root : SealedRoot}
    {record : Bytes} (stored : root.data.observe (objectKey (.record root.reference)) =
      .bytes record) :
    Shaped b (.getInstance :: (Fvapi.Store.ModelWriter.initialization m mode root).program) := by
  refine shaped_instance ?_
  have := shaped_writes (b := False) (mode := mode) (initial := true) (ys := [])
    (more := Fvapi.Store.ModelWriter.calls [.syncDirectory "$parent" "root_parent"] ++
      [.phase "init.dependencies_durable"]) stored (fun _ inside => (nomatch inside)) trivial
      (few_plain rfl)
  have := shaped_plain (b := False) (xs := Fvapi.Store.ModelWriter.calls
      [.openDirectory "$parent" "parent" "root_parent", .stat "parent" .directory,
        .mkdir "$root" "root" true] ++ [.phase "init.root_created"] ++
    Fvapi.Store.ModelWriter.calls [.openDirectory "$root" "root" "root",
      .stat "root" .directory, .create "LOCK" "lock" "lock", .stat "lock" .regular,
      .syncFile "lock", .lock] ++ [.phase "init.locked"] ++
    Fvapi.Store.ModelWriter.calls [.mkdir "records" "records" false, .mkdir "blobs" "blobs" false,
      .mkdir "tmp" "tmp" false] ++ Fvapi.Store.ModelWriter.namespaceDirectories)
    (few_plain rfl) this
  simpa only [Fvapi.Store.ModelWriter.initialization, Fvapi.Store.ModelWriter.start,
    List.append_assoc] using this

theorem shaped_publication (m : MachineOf Held) {mode : NamespaceMode} {before root : SealedRoot}
    {tickets : List String} {unkeyed : List Nat} {record : Bytes}
    (stored : root.data.observe (objectKey (.record root.reference)) = .bytes record) :
    Shaped b (Fvapi.Store.ModelWriter.publication m mode before root tickets unkeyed).program := by
  have tells : ∀ i ∈ (tickets.flatMap fun ticket => [Instruction.completion ticket
      root.state.generation, .phase "completion.released"]) ++
        unkeyed.map Instruction.unkeyedCompletion, Telling i ∧ Plain i := by
    intro i inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨ticket, _, inside⟩ := List.mem_flatMap.mp inside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact ⟨trivial, trivial, id⟩
      · exact ⟨trivial, plain_phase (by decide)⟩
    · obtain ⟨index, _, rfl⟩ := List.mem_map.mp inside
      exact ⟨trivial, trivial, id⟩
  have quiet := shaped_plain (b := False) (ys := []) (fun i inside => (tells i inside).2)
    trivial
  rw [List.append_nil] at quiet
  have staged : ∀ {ys : List Instruction}, Shaped False ys →
      Shaped b (.phase "batch.staged" :: ys) := fun rest =>
    shaped_plain (xs := [_]) (few_plain rfl) rest
  unfold Fvapi.Store.ModelWriter.publication Fvapi.Store.ModelWriter.start
  dsimp only
  by_cases same : before.state.counters.operation = root.state.counters.operation
  · rw [ite_eq_left same]
    exact staged quiet
  · rw [ite_eq_right same]
    have := shaped_writes (b := False) (mode := mode) (initial := false)
      (more := [.phase "dependencies.durable"]) stored (fun i inside => (tells i inside).1) quiet
        (few_plain rfl)
    refine staged ?_
    simpa only [List.append_eq, List.append_assoc, List.cons_append, List.nil_append] using this

theorem shaped_closing (m : MachineOf Held) :
    Shaped b (Fvapi.Store.ModelWriter.closing m).program := by
  have := shaped_plain (b := b) (ys := []) (xs := (Fvapi.Store.ModelWriter.closing m).program)
    (fun i inside => by
      rcases List.mem_cons.mp inside with rfl | inside
      · exact plain_phase (by decide)
      · obtain ⟨item, _, rfl⟩ := List.mem_map.mp inside
        exact ⟨trivial, id⟩) trivial
  rwa [List.append_nil] at this

/-! A teardown: closes, whatever they answer, to its end. -/

/-- What is left of one. -/
def Shutting : List Instruction → Prop
  | [.cleanupEnd] => True
  | .before (.close _) :: rest | .execute (.close _) _ _ _ :: rest | .after _ _ _ _ _ :: rest
  | .afterError _ _ _ _ _ :: rest => Shutting rest
  | _ => False

structure Cleaning (root : Files.RootPath) (m : MachineOf Held) : Prop where
  steady : Steady root m
  first : m.primaryError.isSome = true
  whole : m.cleanupCompleted = false
  idle : m.installed = false
  left : Shutting m.program

theorem cleanup_cleaning {root : Files.RootPath} (steady : Steady root m)
    (idle : m.installed = false)
    (e : RuntimeError) (all : Bool) : Cleaning root (cleanup m e all) where
  steady := ⟨steady.root, steady.unseen, rfl, steady.ids, steady.cursors, steady.temporaries,
    steady.instances, steady.untaped⟩
  first := rfl
  whole := rfl
  idle := idle
  left := by
    have shuts : ∀ items : List Description, Shutting ((items.map fun item =>
        Instruction.before (.close item.slot)) ++ [.cleanupEnd]) := by
      intro items
      induction items with
      | nil => trivial
      | cons item items ih => exact ih
    exact shuts _

theorem Cleaning.turn {sick : Prop} {root : Files.RootPath} {k k' : Kernel}
    (cleaning : Cleaning root m) (turn : Turn hash sick m k m' k') :
    Cleaning root m' ∧ m'.currentAttempted = m.currentAttempted := by
  letI := Held.world hash
  obtain ⟨steady, first, whole, idle, left⟩ := cleaning
  have same := turn_lasting steady turn
  have fields := same.1
  simp only [lasting, Prod.mk.injEq, and_true] at fields
  suffices rest : Shutting m'.program ∧ m'.installed = false ∧
      m'.currentAttempted = m.currentAttempted from
    ⟨⟨steady.turn turn, (congrArg Option.isSome fields.2.2.1).trans first,
      fields.2.2.2.trans whole, rest.2.1, rest.1⟩, rest.2.2⟩
  cases turn with
  | inner _ head other ran =>
    rename_i i rest _
    rw [head] at left
    have quiet : ∀ (s : MachineOf Held) (hook role : String) (event : Unit → Fvapi.Json.Value),
        s.persistence.observed = false →
        @Fvapi.Store.ModelIO.emit Held (Held.world hash) s hook role event = .ok m' → m' = s := by
      intro s hook role event unseen ran
      rw [emit_unseen unseen] at ran
      exact (Except.ok.inj ran).symm
    cases i
    case before call =>
      cases call
      case close slot =>
        unfold Fvapi.Store.ModelIO.action at ran
        cases quiet _ _ _ _ (by exact steady.unseen) ran
        exact ⟨left, idle, rfl⟩
      all_goals exact left.elim
    case after =>
      unfold Fvapi.Store.ModelIO.action at ran
      cases quiet _ _ _ _ (by exact steady.unseen) ran
      exact ⟨left, idle, rfl⟩
    case afterError =>
      unfold Fvapi.Store.ModelIO.action at ran
      cases quiet _ _ _ _ (by exact steady.unseen) ran
      exact ⟨left, idle, rfl⟩
    case cleanupEnd =>
      obtain ⟨e, is⟩ := Option.isSome_iff_exists.mp first
      unfold Fvapi.Store.ModelIO.action at ran
      simp only [is] at ran
      cases ran
    case execute => exact absurd rfl (other _ _ _ _)
    all_goals exact left.elim
  | call _ head issued asks inside _ took =>
    rename_i s c id n role rest fault libc reply result _ _
    obtain ⟨told, program, attempted⟩ := issue_lasting (steady.program rest) issued
    have steady1 : Steady root s := (steady.program _).with told
    have kept : ∀ s' v, result = .ok (s', v) → lasting s' = lasting s ∧ s'.program = s.program :=
      fun s' v is => take_lasting (took.trans (congrArg some is))
    have settled := settle_lasting (hash := hash) (c := c) (id := id) (count := n) (role := role)
      steady1 fun s' v is => (kept s' v is).1
    simp only [lasting, Prod.mk.injEq, true_and] at settled told
    rw [head] at left
    cases c
    case close slot =>
      refine ⟨?_, settled.2.2.2.2.2.trans (told.2.2.2.2.trans idle), ?_⟩
      · have rest' : Shutting s.program := by
          rw [program]
          exact left
        cases result with
        | error failure =>
          have failing : s.primaryError.isSome = true :=
            (congrArg Option.isSome told.2.2.1).trans first
          show Shutting (Fvapi.Store.ModelIO.callFailure s (.close slot) id n role failure).program
          unfold Fvapi.Store.ModelIO.callFailure
          have open' : (Fvapi.Store.ModelIO.closeFailed s (.close slot)).primaryError =
              s.primaryError ∧ (Fvapi.Store.ModelIO.closeFailed s (.close slot)).program =
                s.program := by
            unfold Fvapi.Store.ModelIO.closeFailed
            dsimp only
            split <;> exact ⟨rfl, rfl⟩
          simp only [count_unseen steady1.unseen, open'.1, failing, ↓reduceIte, Id.run, pure]
          show Shutting (Fvapi.Store.ModelIO.closeFailed s (.close slot)).program
          rw [open'.2]
          exact rest'
        | ok pair =>
          obtain ⟨s', v⟩ := pair
          have same' := kept s' v rfl
          have unseen : s'.persistence.observed = false := by
            have := same'.1
            simp only [lasting, Prod.mk.injEq] at this
            exact this.1.2.1.trans steady1.unseen
          show Shutting (Fvapi.Store.ModelIO.callProgress (@Fvapi.Store.ModelIO.updateCount Held
            (Held.world hash) s' (callName (.close slot)) role (some true)) (.close slot) id n role
              v).program
          rw [count_unseen unseen]
          show Shutting s'.program
          rw [same'.2]
          exact rest'
      · rw [settled.2.2.2.2.1, Bool.eq_iff_iff, attempted]
        exact ⟨fun is => is.resolve_right (by rintro ⟨_, _, _, same⟩; cases same), .inl⟩
    all_goals exact left.elim

end Shapes

end FvapiProof.Store.CrashExcuse
