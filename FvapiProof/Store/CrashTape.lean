import FvapiProof.Hash
import FvapiProof.Store.CrashFlow
import FvapiProof.Store.CrashOpening
import FvapiSpec.StoreServe

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.executeStart
  Fvapi.Store.ModelIO.consumeSource Fvapi.Store.ModelIO.randomPurpose
  Fvapi.Store.ModelIO.callFailure Fvapi.Store.ModelIO.callProgress
  Fvapi.Store.ModelIO.closeFailed Fvapi.Store.ModelIO.retryable Fvapi.Store.ModelIO.calls
  Fvapi.Store.ModelIO.parentRole Fvapi.Store.ModelIO.joined from Fvapi.Store.ModelIO
open private Fvapi.Store.Held.draw from Fvapi.Store.Held

/-! U4B, B5: the ids that a run's first calls bring (contract `docs/contracts/U4B-native.md` § 4,
N3): the machine draws them as the reviewed text says (`Drew`), call by call. -/
namespace FvapiProof.Store.CrashTape

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys Fvapi.Store.DevRuntime
open FvapiSpec.StoreNative (Reply Kernel after)
open FvapiSpec.StoreServe (Drew draws)
open FvapiSpec.StoreModel (toEntropy)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashDriver FvapiProof.Store.CrashFlow FvapiProof.Store.CrashObjects
  FvapiProof.Store.CrashPublication

/-! In the reviewed words. -/

section Words

variable {tries tries' : Nat} {got got' : FvapiSpec.Store.Bytes}
  {heard : List (FvapiSpec.StoreNative.Call × Reply)} {tape facts : List FvapiSpec.Store.Entropy}
  {reply : Reply}

/-- What the calls so far have brought, up to a draw that is open: `got` of its bytes are in, its
last `tries` calls were ended by signals. -/
structure Sofar (tries : Nat) (got : FvapiSpec.Store.Bytes)
    (heard : List (FvapiSpec.StoreNative.Call × Reply)) (tape : List FvapiSpec.Store.Entropy) :
    Prop where
  drawn : ∀ call ∈ heard, ∃ size, call.1 = .random size
  goes : ∀ calls rest, Drew tries got calls rest → Drew 0 [] (heard.reverse ++ calls) (tape ++ rest)

theorem sofar_nil : Sofar 0 [] [] [] where
  drawn := fun _ inside => nomatch inside
  goes := fun _ _ drew => drew

/-- One call on: what its answer leaves open, the facts that it completes. -/
def Onward (tries : Nat) (got : FvapiSpec.Store.Bytes) (reply : Reply) (tries' : Nat)
    (got' : FvapiSpec.Store.Bytes) (facts : List FvapiSpec.Store.Entropy) : Prop :=
  ∀ calls rest, Drew tries' got' calls rest →
    Drew tries got ((.random (16 - got.length), reply) :: calls) (facts ++ rest)

theorem Sofar.one (sofar : Sofar tries got heard tape)
    (one : Onward tries got reply tries' got' facts) :
    Sofar tries' got' ((.random (16 - got.length), reply) :: heard) (tape ++ facts) where
  drawn := fun call inside => by
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨_, rfl⟩
    · exact sofar.drawn call inside
  goes := fun calls rest drew => by
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      sofar.goes _ _ (one calls rest drew)

private theorem takes_all {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true) →
    l.takeWhile p = l
  | [], _ => rfl
  | x :: l, all => by
    rw [List.takeWhile_cons, ite_eq_left (all x List.mem_cons_self),
      takes_all fun y inside => all y (List.mem_cons_of_mem _ inside)]

private theorem takes_less {α : Type} {p : α → Bool} {y : α} : ∀ {l : List α},
    (∃ x ∈ l, p x = false) ∨ p y = false → (l ++ [y]).takeWhile p = l.takeWhile p
  | [], other => by
    rcases other with ⟨_, inside, _⟩ | other
    · cases inside
    · simp [other]
  | x :: l, other => by
    cases here : p x with
    | false => simp [here]
    | true =>
      simp only [List.cons_append, List.takeWhile_cons, here, ↓reduceIte]
      refine congrArg _ (takes_less ?_)
      rcases other with ⟨z, inside, not⟩ | other
      · rcases List.mem_cons.mp inside with rfl | inside
        · rw [here] at not
          cases not
        · exact .inl ⟨z, inside, not⟩
      · exact .inr other

/-- No draw is open. -/
theorem Sofar.over (sofar : Sofar 0 [] heard tape) : Drew 0 [] (draws heard.reverse) tape := by
  have all := sofar.goes [] [] .nothing
  rw [List.append_nil, List.append_nil] at all
  rwa [show draws heard.reverse = heard.reverse from takes_all fun call inside => by
    obtain ⟨size, is⟩ := sofar.drawn call (List.mem_reverse.mp inside)
    simp only [is]]

private theorem draws_not {call : FvapiSpec.StoreNative.Call × Reply}
    (other : ∀ size, call.1 ≠ .random size) :
    (match call.1 with | .random _ => true | _ => false) = false := by
  obtain ⟨call, reply⟩ := call
  cases call <;> first | rfl | exact absurd rfl (other _)

/-- A call that draws nothing, or one behind such a call, brings no id. -/
theorem draws_more {call : FvapiSpec.StoreNative.Call}
    (behind : (∃ call ∈ heard, ∀ size, call.1 ≠ .random size) ∨ ∀ size, call ≠ .random size) :
    draws ((call, reply) :: heard).reverse = draws heard.reverse := by
  unfold draws
  rw [List.reverse_cons]
  refine takes_less ?_
  rcases behind with ⟨other, inside, not⟩ | not
  · exact .inl ⟨other, List.mem_reverse.mpr inside, draws_not not⟩
  · exact .inr (draws_not not)

end Words

/-! The machine. -/

section Machine

variable {hash : Hash} {m m' s : MachineOf Held} {k k' : Kernel} {root : Files.RootPath}
  {tries : Nat} {got : FvapiSpec.Store.Bytes} {rest : List Instruction}

/-- Its draw has begun: `got` of the bytes are in. -/
structure Holding (m : MachineOf Held) (got : FvapiSpec.Store.Bytes) : Prop where
  active : m.entropyActive.isSome = true
  purpose : m.entropyPurpose = some .ids
  offset : m.entropyOffset = got.length
  short : got.length < 16
  bytes : got ≠ [] → m.persistence.drawn.data.toList = got

/-- It draws an id: no call is answered yet, or some bytes are in; the last `tries` calls were ended
by signals. -/
structure Draft (m : MachineOf Held) (tries : Nat) (got : FvapiSpec.Store.Bytes) : Prop where
  first : m.primaryError = none
  collects : m.collectingEntropy = true
  retries : m.retries = tries
  bound : tries ≤ 64
  held : m.entropyActive = none ∧ got = [] ∨ Holding m got

theorem Draft.same (draft : Draft m tries got) (same : plain m' = plain m)
    (retries : m'.retries = m.retries) : Draft m' tries got where
  first := (same_of same MachineOf.primaryError fun _ => rfl).trans draft.first
  collects := (same_of same MachineOf.collectingEntropy fun _ => rfl).trans draft.collects
  retries := retries.trans draft.retries
  bound := draft.bound
  held := draft.held.imp
    (fun ⟨idle, nothing⟩ =>
      ⟨(same_of same MachineOf.entropyActive fun _ => rfl).trans idle, nothing⟩)
    fun holding => ⟨(same_of same MachineOf.entropyActive fun _ => rfl) ▸ holding.active,
      (same_of same MachineOf.entropyPurpose fun _ => rfl).trans holding.purpose,
      (same_of same MachineOf.entropyOffset fun _ => rfl).trans holding.offset, holding.short,
      fun some' => (congrArg (fun p : Held => p.drawn.data.toList)
        (same_of same MachineOf.persistence fun _ => rfl)).trans (holding.bytes some')⟩

/-- Its call on the way to the kernel. -/
theorem draft_issue {role : String} {fault : Option ModelFaults.Result} (steady : Steady root m)
    (draft : Draft m tries got)
    (ran : @issue Held (Held.world hash) m (.random .ids) role = .ok (s, fault)) :
    s.program = m.program ∧ Draft s tries got ∧ Holding s got ∧ s.persistence = m.persistence := by
  letI := Held.world hash
  unfold issue at ran
  rw [count_unseen steady.unseen] at ran
  unfold Fvapi.Store.ModelIO.executeStart at ran
  dsimp only [Fvapi.Store.ModelIO.randomPurpose, bind, Except.bind, pure, Except.pure] at ran
  rcases draft.held with ⟨idle, rfl⟩ | holding
  · have none' : ¬ m.entropyActive.isSome = true := by rw [idle]; exact Bool.false_ne_true
    rw [ite_eq_right none'] at ran
    dsimp only at ran
    have unseen : @World.observed Held (Held.world hash)
        { (Fvapi.Store.ModelIO.consumeSource m .ids) with
          entropyActive := some (m.entropyActive.getD
            ((ModelIO.source m .ids).head?.getD .unavailable))
          entropyPurpose := some .ids
          entropyOffset := 0 } = false := steady.unseen
    simp only [unseen, Bool.not_false, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    have holding : Holding { (Fvapi.Store.ModelIO.consumeSource m .ids) with
        entropyActive := some (m.entropyActive.getD
          ((ModelIO.source m .ids).head?.getD .unavailable))
        entropyPurpose := some .ids
        entropyOffset := 0 } [] := ⟨rfl, rfl, rfl, by decide, fun some' => absurd rfl some'⟩
    exact ⟨rfl, ⟨draft.first, draft.collects, draft.retries, draft.bound, .inr holding⟩, holding,
      rfl⟩
  · have right : ¬ m.entropyPurpose ≠ some .ids := fun other => other holding.purpose
    rw [ite_eq_left holding.active, ite_eq_right right] at ran
    dsimp only at ran
    have unseen : @World.observed Held (Held.world hash) m = false := steady.unseen
    simp only [unseen, Bool.not_false, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    exact ⟨rfl, draft, holding, rfl⟩

/-- What an answer makes of a draw. -/
inductive Answered (tries : Nat) (got : FvapiSpec.Store.Bytes) (reply : Reply)
    (rest : List Instruction) (m' : MachineOf Held) : Prop
  | more {tries' : Nat} {got' : FvapiSpec.Store.Bytes} :
      Then m' (.before (.random .ids) :: rest) → Draft m' tries' got' →
      Onward tries got reply tries' got' [] → Answered tries got reply rest m'
  | told {fact : Entropy} : Then m' rest → m'.lastFact = some fact → m'.retries = 0 →
      Onward tries got reply 0 [] [toEntropy fact] → Answered tries got reply rest m'

private theorem answered_error {id count code : Nat} {role : String}
    (unseen : m.persistence.observed = false) (draft : Draft m tries got)
    (holding : Holding m got) :
    Answered tries got (.errno (code + 1)) m.program
      (@settle Held (Held.world hash) m (.random .ids) id count role
        (.error (.io (callName (.random .ids)) (.errno (code + 1)) none))) := by
  letI := Held.world hash
  show Answered _ _ _ _ (Fvapi.Store.ModelIO.callFailure m (.random .ids) id count role _)
  unfold Fvapi.Store.ModelIO.callFailure
  have open' : Fvapi.Store.ModelIO.closeFailed m (.random .ids) = m := rfl
  have none' : ¬ m.primaryError.isSome = true := by
    rw [draft.first]
    exact Bool.false_ne_true
  have errno : World.errnoOf m (.random .ids)
      (.io (callName (.random .ids)) (.errno (code + 1)) none) = code + 1 := rfl
  have once : Fvapi.Store.ModelIO.retryable (.random .ids) = true := rfl
  have entropy : callName (.random .ids) = "entropy" := rfl
  simp only [count_unseen unseen, open', errno]
  rw [ite_eq_right none']
  by_cases four : code + 1 = 4
  · by_cases little : m.retries < 64
    · simp only [four, once, little, and_self, ↓reduceIte]
      have little : tries < 64 := draft.retries ▸ little
      refine .more (tries' := tries + 1) (got' := got) ⟨_, .afterError, rfl⟩ ⟨draft.first,
        draft.collects, congrArg (· + 1) draft.retries, little, .inr ⟨holding.active,
          holding.purpose, holding.offset, holding.short, holding.bytes⟩⟩ ?_
      exact fun calls rest drew => .again little drew
    · simp only [four, once, little, and_self, ↓reduceIte, entropy, draft.collects]
      refine .told (fact := .unavailable) ⟨_, .afterError, rfl⟩ rfl rfl ?_
      have last : tries = 64 := Nat.le_antisymm draft.bound (Nat.not_lt.mp (draft.retries ▸ little))
      exact fun calls rest drew => .lost (.inr (.inr ⟨last, rfl⟩)) drew
  · simp only [four, false_and, ↓reduceIte, entropy, true_and, draft.collects]
    refine .told (fact := .unavailable) ⟨_, .afterError, rfl⟩ rfl rfl ?_
    exact fun calls rest drew => .lost (.inr (.inl ⟨_, four, rfl⟩)) drew

private theorem answered_bytes {id count : Nat} {role : String} {bytes : Fvapi.Store.Bytes}
    (unseen : m.persistence.observed = false) (untaped : m.persistence.taped = false)
    (draft : Draft m tries got) (holding : Holding m got)
    (fits : ¬ 16 - m.entropyOffset < bytes.size) :
    Answered tries got (.bytes bytes.data.toList) m.program
      (@settle Held (Held.world hash) m (.random .ids) id count role
        (Fvapi.Store.Held.draw m bytes)) := by
  letI := Held.world hash
  have settled : ∀ (after : MachineOf Held) (value : Nat), after.persistence.observed = false →
      settle m (.random .ids) id count role (.ok (after, value)) =
        Fvapi.Store.ModelIO.callProgress after (.random .ids) id count role value :=
    fun after value unseen => congrArg
      (Fvapi.Store.ModelIO.callProgress · (.random .ids) id count role value)
        (count_unseen (hash := hash) unseen _ _ _)
  have random : (Fvapi.Store.ModelIO.randomPurpose (.random .ids)).isSome = true := rfl
  have short := holding.short
  rw [holding.offset] at fits
  have list : (if m.entropyOffset = 0 then bytes else
      Fvapi.Store.joined m.persistence.drawn bytes).data.toList = got ++ bytes.data.toList := by
    rw [holding.offset]
    by_cases nothing : got = []
    · rw [ite_eq_left (by rw [nothing]; rfl), nothing, List.nil_append]
    · rw [ite_eq_right fun none' => nothing (List.eq_nil_of_length_eq_zero none'),
        FvapiProof.Store.CrashReach.joined_list, holding.bytes nothing]
  unfold Fvapi.Store.Held.draw
  rw [ite_eq_right (by rw [untaped]; exact Bool.false_ne_true)]
  dsimp only
  generalize (if m.entropyOffset = 0 then bytes else
    Fvapi.Store.joined m.persistence.drawn bytes) = drawn at list ⊢
  have size : drawn.size = got.length + bytes.size := by
    rw [FvapiProof.Bytes.size_toList drawn, list, List.length_append,
      ← FvapiProof.Bytes.size_toList]
  by_cases small : drawn.size < 16
  · rw [ite_eq_left small, settled { m with persistence := { m.persistence with drawn } } _ unseen]
    unfold Fvapi.Store.ModelIO.callProgress
    simp only [random, ↓reduceIte]
    by_cases nothing : bytes.size = 0
    · simp only [nothing, ↓reduceIte, draft.collects]
      refine .told (fact := .unavailable) ⟨_, .after, rfl⟩ rfl rfl ?_
      have empty : bytes.data.toList = [] := List.eq_nil_of_length_eq_zero
        ((FvapiProof.Bytes.size_toList bytes).symm.trans nothing)
      rw [empty]
      exact fun calls rest drew => .lost (.inl rfl) drew
    · have less : m.entropyOffset + bytes.size < 16 := by
        rw [holding.offset, ← size]
        exact small
      simp only [nothing, less, ↓reduceIte]
      have some' : bytes.data.toList ≠ [] := fun none' => nothing (by
        rw [FvapiProof.Bytes.size_toList bytes, none']
        rfl)
      have long : (got ++ bytes.data.toList).length = got.length + bytes.size := by
        rw [List.length_append, ← FvapiProof.Bytes.size_toList]
      refine .more (tries' := 0) (got' := got ++ bytes.data.toList) ⟨_, .after, rfl⟩ ⟨draft.first,
        draft.collects, rfl, Nat.zero_le _, .inr ⟨holding.active, holding.purpose, ?_, ?_,
          fun _ => list⟩⟩ ?_
      · rw [long, ← holding.offset]
        rfl
      · rw [long, ← size]
        exact small
      · have less : got.length + bytes.data.toList.length < 16 := by
          rw [← List.length_append, long, ← size]
          exact small
        exact fun calls rest drew => .part some' less drew
  · rw [ite_eq_right small, settled { m with
      persistence := { m.persistence with drawn := .empty }
      entropyActive := some (.candidate (Fvapi.Hash.hex drawn)) } _ unseen]
    unfold Fvapi.Store.ModelIO.callProgress
    simp only [random, ↓reduceIte]
    have nothing : ¬ bytes.size = 0 := by omega
    have less : ¬ m.entropyOffset + bytes.size < 16 := by
      rw [holding.offset, ← size]
      exact small
    simp only [nothing, less, ↓reduceIte, Option.getD_some]
    refine .told (fact := .candidate (Fvapi.Hash.hex drawn)) ⟨_, .after, rfl⟩ rfl rfl ?_
    have written : Fvapi.Hash.hex drawn =
        String.ofList (FvapiSpec.Hash.hexChars (got ++ bytes.data.toList)) := by
      rw [← list, ← FvapiProof.Hash.hex_exact drawn, String.ofList_toList]
    show Onward _ _ _ _ _ [.candidate (Fvapi.Hash.hex drawn)]
    rw [written]
    refine fun calls rest drew => .whole ?_ drew
    rw [← FvapiProof.Bytes.size_toList]
    omega

/-- It waits for an answer to its draw. -/
structure Asking (m : MachineOf Held) (tries : Nat) (got : FvapiSpec.Store.Bytes) : Prop where
  program : ∃ id n role, m.program = [.execute (.random .ids) id n role, .randomDone]
  draft : Draft m tries got

/-- An answer to its call. -/
theorem asking_heard {libc : Files.Call} {reply : Files.Reply} (steady : Steady root m)
    (asking : Asking m tries got) (answer : Heard hash m k libc reply m' k') :
    callOf libc = .random (16 - got.length) ∧
      Answered tries got (replyOf reply) [.randomDone] m' := by
  obtain ⟨⟨id, n, role, head⟩, draft⟩ := asking
  obtain ⟨⟨c, id', n', role', rest', s, fault, result, head', issued, asks, took, rfl⟩, inside⟩ :=
    answer
  rw [head] at head'
  cases head'
  obtain ⟨program, draft', holding, same⟩ := draft_issue (steady.program [.randomDone])
    ⟨draft.first, draft.collects, draft.retries, draft.bound, draft.held.imp_right fun holding =>
      ⟨holding.active, holding.purpose, holding.offset, holding.short, holding.bytes⟩⟩ issued
  have unseen : s.persistence.observed = false := by rw [same]; exact steady.unseen
  have untaped : s.persistence.taped = false := by rw [same]; exact steady.untaped
  have program : s.program = [.randomDone] := program
  have asks : some (Files.Call.random (16 - s.entropyOffset)) = some libc := asks
  cases asks
  refine ⟨by rw [holding.offset]; rfl, ?_⟩
  rw [← program]
  cases reply with
  | errno code =>
    cases code with
    | zero => cases took
    | succ code =>
      cases (Option.some.inj took)
      exact answered_error unseen draft' holding
  | bytes bytes =>
    have took : (if 16 - s.entropyOffset < bytes.size then none else
      some (Fvapi.Store.Held.draw s bytes)) = some result := took
    split at took
    · cases took
    · next fits =>
      cases took
      exact answered_bytes unseen untaped draft' holding fits
  | _ => cases took

/-! Its instructions between two calls. -/

/-- What records alone is always carried out. -/
theorem then_inner {program : List Instruction} (steady : Steady root m) (then' : Then m program) :
    ∃ b, Inner hash m b ∧ b.program = program ∧ plain b = plain m ∧ b.retries = m.retries := by
  obtain ⟨i, hook, head⟩ := then'
  obtain ⟨b, ran⟩ := records_run (hash := hash) (m := { m with program := program }) (.inl hook)
    steady.unseen
  have same := hook_ran hook ran
  exact ⟨b, .step steady.going head (by cases hook <;> simp) ran (.refl b), same.2.1, same.1,
    same.2.2⟩

theorem before_inner {c : ModelIO.Call} (steady : Steady root m)
    (head : m.program = .before c :: rest) : ∃ b id n role, Inner hash m b ∧
      b.program = .execute c id n role :: rest ∧ plain b = plain m ∧ b.retries = m.retries := by
  obtain ⟨b, ran⟩ := records_run (hash := hash) (m := { m with program := rest })
    (.inr ⟨c, rfl⟩) steady.unseen
  obtain ⟨same, ⟨id, n, role, program⟩, retries⟩ := before_ran ran
  exact ⟨b, id, n, role, .step steady.going head (by simp) ran (.refl b), program, same, retries⟩

/-- What a run that draws comes to: its next call, or the fact. -/
inductive Comes (hash : Hash) (tries : Nat) (got : FvapiSpec.Store.Bytes) (reply : Reply)
    (m : MachineOf Held) : Prop
  | waits {b : MachineOf Held} {tries' : Nat} {got' : FvapiSpec.Store.Bytes} : Inner hash m b →
      Asking b tries' got' → Onward tries got reply tries' got' [] → Comes hash tries got reply m
  | over {b : MachineOf Held} {fact : Entropy} : Inner hash m b → b.program = [] →
      b.lastFact = some fact → b.retries = 0 → Onward tries got reply 0 [] [toEntropy fact] →
      Comes hash tries got reply m

theorem Answered.comes {reply : Reply} (answered : Answered tries got reply [.randomDone] m)
    (steady : Steady root m) : Comes hash tries got reply m := by
  cases answered with
  | more then' draft onward =>
    obtain ⟨m1, inner1, program1, same1, retries1⟩ := then_inner (hash := hash) steady then'
    obtain ⟨m2, id, n, role, inner2, program2, same2, retries2⟩ :=
      before_inner (hash := hash) (inner1.told steady).1 program1
    exact .waits (inner1.trans inner2) ⟨⟨id, n, role, program2⟩,
      (draft.same same1 retries1).same same2 retries2⟩ onward
  | told then' fact retries onward =>
    obtain ⟨m1, inner1, program1, same1, retries1⟩ := then_inner (hash := hash) steady then'
    have fact1 := (same_of same1 MachineOf.lastFact fun _ => rfl).trans fact
    refine .over (inner1.trans (.step (inner1.told steady).1.going program1 (by simp)
      (m1 := { m1 with program := [], collectingEntropy := false }) ?_ (.refl _))) rfl fact1
        (retries1.trans retries) onward
    unfold Fvapi.Store.ModelIO.action
    simp only [fact1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- A draw begins. -/
theorem draft_start (steady : Steady root m) (head : m.program = [.getRandom .ids])
    (first : m.primaryError = none) (idle : m.entropyActive = none) (retries : m.retries = 0) :
    ∃ b, Inner hash m b ∧ Asking b 0 [] := by
  obtain ⟨b, id, n, role, inner, program, same, retries'⟩ := before_inner (hash := hash)
    (m := { m with
      collectingEntropy := true
      lastFact := none
      lastEntropy := none
      program := [.before (.random .ids), .randomDone] })
    ⟨steady.root, steady.unseen, steady.going, steady.ids, steady.cursors, steady.temporaries,
      steady.instances, steady.untaped⟩ rfl
  have draft : Draft { m with
      collectingEntropy := true
      lastFact := none
      lastEntropy := none
      program := [.before (.random .ids), .randomDone] } 0 [] :=
    ⟨first, rfl, retries, Nat.zero_le _, .inl ⟨idle, rfl⟩⟩
  exact ⟨b, .step steady.going head (by simp) rfl inner, ⟨id, n, role, program⟩,
    draft.same same retries'⟩

end Machine

/-! The driver goes on in one way alone. -/

section Ways

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  {good done : MachineOf Held → Kernel → Prop} {m b : MachineOf Held} {k : Kernel}
  {state : Native.State} {pending : Deferred} {out : ModelOps.SegmentOf Held}

/-- Up to its next call. -/
theorem flow_waits {c : ModelIO.Call} {id n : Nat} {role : String} {rest : List Instruction}
    (inner : Inner hash m b) (head : b.program = .execute c id n role :: rest)
    (flow : Flow hash state pending m out) : out = .paused pending b := by
  obtain ⟨waiting, went'⟩ := run_waits (hash := hash) head
  cases flow.inner inner with
  | waits went _ =>
    rw [went'] at went
    cases went
    rfl
  | told went => rw [went'] at went; cases went
  | cleans went => rw [went'] at went; cases went
  | refused went idle => rw [went'] at went; cases went; rw [waiting] at idle; cases idle
  | stopped went idle => rw [went'] at went; cases went; rw [waiting] at idle; cases idle
  | advanced went idle => rw [went'] at went; cases went; rw [waiting] at idle; cases idle
  | over went idle => rw [went'] at went; cases went; rw [waiting] at idle; cases idle

/-- A call that draws nothing asks the kernel for no random byte. -/
theorem asks_calm {c : ModelIO.Call} {id n : Nat} {role : String} {rest : List Instruction}
    (head : m.program = .execute c id n role :: rest)
    (calm : Fvapi.Store.ModelIO.randomPurpose c = none) {libc : Files.Call}
    (asks : Asks hash m libc) (size : Nat) : callOf libc ≠ .random size := by
  obtain ⟨c', id', n', role', rest', s, fault, head', _, asks⟩ := asks
  rw [head] at head'
  cases head'
  intro is
  cases libc <;> cases is
  cases c <;> first
    | (cases calm; done)
    | (simp [Held.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at asks; done)
    | (simp only [Held.request] at asks
       split at asks <;> simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at asks)

/-- What holds of a piece of a program holds along it, its end being the end of the program. -/
theorem keeps_inner (over : ∀ {m k}, done m k → m.program = [])
    (keeps : Keeps hash sick ask good done m k) (inner : Inner hash m b) :
    Keeps hash sick ask good done b k := by
  induction inner with
  | refl => exact keeps
  | step going head other ran _ ih =>
    exact ih ((keeps.next fun is => by
      rw [over is] at head
      cases head).2.2.2.2 _ _ (.inner going head other ran))

theorem keeps_over (keeps : Keeps hash sick ask good done m k) (ended : m.program = []) :
    done m k := by
  cases keeps with
  | reach is => exact is
  | on going => exact absurd ended going.left

end Ways

/-! What a publication begins with. -/

section First

variable {hash : Hash} {root : Files.RootPath} {rest : List Instruction}

/-- What asks no kernel is carried out up to the next piece. -/
theorem silent_inner : ∀ {is : List Instruction} {m : MachineOf Held}, Steady root m →
    (∀ i ∈ is, Silent i) → m.program = is ++ rest → ∃ b, Inner hash m b ∧ b.program = rest
  | [], m, _, _, head => ⟨m, .refl m, head⟩
  | i :: is, m, steady, silent, head => by
    have here := silent i List.mem_cons_self
    obtain ⟨m1, ran⟩ : ∃ m1, @Fvapi.Store.ModelIO.action Held (Held.world hash)
        { m with program := is ++ rest } i = .ok m1 := by
      cases here with
      | phase other => exact records_run (.inl (.phase other)) steady.unseen
      | completion =>
        unfold Fvapi.Store.ModelIO.action
        have unseen : @World.observed Held (Held.world hash) { m with program := is ++ rest } =
          false := steady.unseen
        simp only [unseen, Bool.not_false, ↓reduceIte]
        exact ⟨_, rfl⟩
      | unkeyed =>
        unfold Fvapi.Store.ModelIO.action
        exact ⟨_, emit_unseen (by exact steady.unseen) _ _ _⟩
    have inner : Inner hash m m1 :=
      .step steady.going head (by cases here <;> simp) ran (.refl m1)
    obtain ⟨b, more, ended⟩ := silent_inner (inner.told steady).1
      (fun j inside => silent j (List.mem_cons_of_mem _ inside)) (silent_ran here ran).2
    exact ⟨b, inner.trans more, ended⟩

/-- A file below another directory than the root: this one is seen to first. -/
private theorem file_ran {m : MachineOf Held} {job : FileJob} (inside : parentPath job.path ≠ "") :
    ∃ rest, @Fvapi.Store.ModelIO.action Held (Held.world hash) m (.file job) = .ok { m with
      program := .before (.mkdir (parentPath job.path) (Fvapi.Store.ModelIO.parentRole job)
        false) :: rest } := by
  refine ⟨.before (.openDirectory (parentPath job.path) "shard"
    (Fvapi.Store.ModelIO.parentRole job)) :: .before (.stat "shard" .directory) :: .fileBody job ::
      m.program, ?_⟩
  unfold Fvapi.Store.ModelIO.action
  simp only [inside, ↓reduceIte, Fvapi.Store.ModelIO.calls, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  rfl

/-- One that writes a new root sees to the first object's directory, or to its records': its first
call draws nothing. -/
theorem writes_first {m : MachineOf Held} (steady : Steady root m) {mode : NamespaceMode}
    {items : List CacheEntry} (named : ∀ item ∈ items, Named item.key) {key : ObjectKey}
    {record bytes : Fvapi.Store.Bytes} {generation : RecordRef .generation} {number : Nat}
    (head : m.program = .phase "batch.staged" ::
      (writes mode items key record bytes generation number ++ rest)) :
    ∃ b c id n role rest', Inner hash m b ∧ b.program = .execute c id n role :: rest' ∧
      Fvapi.Store.ModelIO.randomPurpose c = none := by
  obtain ⟨m1, inner1, program1, _, _⟩ := then_inner (hash := hash) steady
    ⟨_, .phase (by decide), head⟩
  have steady1 := (inner1.told steady).1
  cases items with
  | nil =>
    obtain ⟨b, id, n, role, inner, program, _, _⟩ := before_inner (hash := hash) steady1 program1
    exact ⟨b, _, id, n, role, _, inner1.trans inner, program, rfl⟩
  | cons item items =>
    have shard := (named item List.mem_cons_self).shard
    have some' : parentPath (objectPath item.key) ≠ "" := by
      rw [FvapiProof.Store.CrashOpening.shard_path (named item List.mem_cons_self)]
      exact (FvapiProof.Store.CrashPath.joined_plain
        (FvapiProof.Store.CrashPath.hex_free shard (by decide))
          (FvapiProof.Store.CrashPath.hex_component shard (by decide)).1).1
    obtain ⟨rest2, ran⟩ := file_ran (hash := hash) (m := { m1 with program := _ })
      (job := ⟨objectPath item.key, item.bytes, "object_temp", mode, .immutable []⟩) some'
    have inner2 := Inner.step (hash := hash) steady1.going program1 (by simp) ran (.refl _)
    obtain ⟨b, id, n, role, inner, program, _, _⟩ := before_inner (hash := hash)
      (inner2.told steady1).1 rfl
    exact ⟨b, _, id, n, role, _, (inner1.trans inner2).trans inner, program, rfl⟩

end First

end FvapiProof.Store.CrashTape
