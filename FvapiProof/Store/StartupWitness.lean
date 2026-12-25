import FvapiProof.Store.Model.PreservesComplete
import FvapiProof.Store.Model.Apply

/-! S3 canonical-witness completeness, reviewed (spec) side: each stored event's canonical typed
command reproduces the original accepted step's after-state. -/
namespace FvapiProof.Store.StartupWitness

open FvapiSpec.Store

theorem find?_of_stronger {α : Type} {p q : α → Bool} {x : α} :
    ∀ {l : List α}, l.find? p = some x → (∀ y, q y = true → p y = true) → q x = true →
      l.find? q = some x
  | [], found, _, _ => by simp at found
  | y :: ys, found, implies, holds => by
    simp only [List.find?_cons] at found ⊢
    cases hp : p y with
    | true =>
      simp only [hp] at found
      cases found
      simp [holds]
    | false =>
      simp only [hp] at found
      have hq : q y = false := by
        cases hq : q y with
        | true => simp [implies y hq] at hp
        | false => rfl
      simp only [hq]
      exact find?_of_stronger found implies holds

/-- request-replay's canonical witness = the first caller-owned keyed request origin's intent +
key at facts ⟨received, []⟩: accepted from the same prestate with the same after-state (replay
appends only its audit + event; the replayed row lives in the discarded result). -/
theorem replayCanonical {s next : State} {ctx : Context} {intent : Intent} {key : String}
    {facts : Facts} {result : Result} (valid : s.Valid)
    (applied : Apply structuralPolicy s (.request ctx intent (some key)) facts next (.ok result))
    (replay : (idempotentOrigin s ctx.actor.caller key).isSome = true) :
    ∃ origin intent' key', s.origins.find? (fun o => o.caller == ctx.actor.caller &&
        o.kind == .request && o.idempotency.isSome) = some origin ∧
      origin.intent = some intent' ∧ origin.idempotency = some key' ∧
      ∃ result', Apply structuralPolicy s (.request ctx intent' (some key'))
        ⟨ctx.received, []⟩ next (.ok result') := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, origins, _⟩ := valid
  obtain ⟨originB, foundB⟩ := Option.isSome_iff_exists.mp replay
  cases applied with
  | accepted noFail allocation success =>
    rename_i ids
    -- the original step was the replay success
    have replayed : next = extend s "request-replay" ctx.actor.caller
        [auditFor s ctx "request" 202 "replay"] [] [] [] [] [] [] [] := by
      cases success with
      | requestNew _ unused => simp [unused key rfl] at foundB
      | requestReplay => rfl
    have wellFormed : commandWellFormed facts (.request ctx intent (some key)) :=
      Classical.byContradiction fun bad => noFail _ (Fails.invalid (Or.inl bad))
    have bound : callerBindings s (.request ctx intent (some key)) :=
      Classical.byContradiction fun bad => noFail _ (Fails.binding bad)
    obtain ⟨contextValid, _, _, _⟩ := wellFormed
    -- the first keyed request origin of this caller
    have memB := List.mem_of_find?_eq_some foundB
    have predB := List.find?_some foundB
    obtain ⟨origin, found⟩ : ∃ origin, s.origins.find? (fun o => o.caller == ctx.actor.caller &&
        o.kind == .request && o.idempotency.isSome) = some origin := by
      cases h : s.origins.find? (fun o => o.caller == ctx.actor.caller && o.kind == .request &&
          o.idempotency.isSome) with
      | none =>
        have := List.find?_eq_none.mp h originB memB
        simp only [Bool.and_eq_true, beq_iff_eq] at predB
        simp [predB.1.1, predB.1.2, predB.2] at this
      | some origin => exact ⟨origin, rfl⟩
    have memA := List.mem_of_find?_eq_some found
    have predA := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at predA
    obtain ⟨⟨callerA, kindA⟩, keyA, idemA⟩ := predA
    obtain ⟨originValid, ⟨rowA, latestA⟩, _⟩ := origins origin memA
    obtain ⟨_, _, _, _, _, _, kindClause⟩ := originValid
    rw [kindA] at kindClause
    obtain ⟨intentA, intentAt, intentValid, _, keyToken⟩ := kindClause
    have keyed : idempotentOrigin s ctx.actor.caller keyA = some origin := by
      unfold idempotentOrigin
      refine find?_of_stronger found ?_ ?_
      · intro y holds
        simp only [Bool.and_eq_true, beq_iff_eq] at holds ⊢
        exact ⟨holds.1, by simp [holds.2]⟩
      · simp [callerA, kindA, idemA]
    have replayAt : requestReplay s ctx (some keyA) = some origin := keyed
    refine ⟨origin, intentA, keyA, found, intentAt, idemA, .replay rowA, ?_⟩
    rw [replayed]
    refine Apply.accepted ?_ (Allocations.none (by simp [needsRow, replayAt]) rfl)
      (Success.requestReplay keyed intentAt (by rw [← callerA]; exact latestA))
    intro error failure
    cases failure with
    | invalid bad =>
      rcases bad with bad | bad
      · exact bad ⟨contextValid, intentValid, by
          intro k member
          cases member
          exact keyToken keyA idemA, contextValid.2.1⟩
      · exact bad (by intro none; simp [replayAt] at none)
    | binding bad => exact bad bound
    | basis bad => exact bad
    | missingLookup same => cases same
    | missingCheck same => cases same
    | missingRow same => cases same
    | missingAdmissionRow same => cases same
    | rowCAS same => cases same
    | entryCAS same => cases same
    | admissionRowCAS same => cases same
    | duplicateEntry same => cases same
    | entryExhausted same => cases same
    | duplicateReceipt same => cases same
    | intent same other differs =>
      cases same
      rw [keyed] at other
      cases other
      exact differs intentAt
    | owner bad => exact bad trivial
    | entropy allocated =>
      cases allocated with
      | firstFailure needs => simp [needsRow, needsAnswer, replayAt] at needs
      | secondFailure needs => simp [needsRow, replayAt] at needs
    | collision allocated =>
      cases allocated with
      | firstFailure needs => simp [needsRow, needsAnswer, replayAt] at needs
      | secondFailure needs => simp [needsRow, replayAt] at needs
    | overflow _ succeeded overflowing =>
      cases succeeded with
      | requestNew _ unused => simp [unused keyA rfl] at keyed
      | requestReplay =>
        rw [← replayed] at overflowing
        exact noFail _ (Fails.overflow allocation success overflowing)

theorem allocateFresh {used : List String} {budget : Nat} {entropy : List Entropy} {id : String}
    {rest : List Entropy} (allocated : Allocate used budget entropy (.ok id) rest) :
    Hex 32 id ∧ id ∉ used := by
  generalize equal : (Except.ok id : Except AllocationError String) = result at allocated
  induction allocated with
  | empty => cases equal
  | unavailable => cases equal
  | fresh _ hex unused =>
    cases equal
    exact ⟨hex, unused⟩
  | exhausted => cases equal
  | collision _ _ _ _ ih => exact ih equal

/-- request-created's canonical witness = the same command at facts ⟨now, [origin.id]⟩: the
allocated row id alone as entropy reproduces the same allocation + after-state. -/
theorem createdCanonical {s next : State} {ctx : Context} {intent : Intent}
    {key : Option String} {facts : Facts} {result : Result}
    (applied : Apply structuralPolicy s (.request ctx intent key) facts next (.ok result))
    (unkeyed : requestReplay s ctx key = none) :
    ∃ id, Apply structuralPolicy s (.request ctx intent key) ⟨facts.now, [.candidate id]⟩ next
        (.ok result) ∧
      ∃ origin row, next.origins = s.origins ++ [origin] ∧ next.revisions = s.revisions ++ [row] ∧
        origin.id = id ∧ row.updated = facts.now := by
  cases applied with
  | accepted noFail allocation success =>
    rename_i ids
    have alloc₀ := allocation
    have succ₀ := success
    have needs : needsRow s (.request ctx intent key) = true := by simp [needsRow, unkeyed]
    cases allocation with
    | none noRow _ => simp [needs] at noRow
    | answer _ noAnswer _ => simp [needsAnswer] at noAnswer
    | both _ noAnswer _ _ => simp [needsAnswer] at noAnswer
    | @row id rest _ _ allocated =>
      obtain ⟨hex, unused⟩ := allocateFresh allocated
      have single : Allocate (allocatedIds s) 8 [.candidate id] (.ok id) [] :=
        Allocate.fresh (by decide) hex unused
      cases success with
      | requestReplay replayed _ _ =>
        simp [requestReplay, replayed] at unkeyed
      | requestNew rowAt unusedKey originAt rowAtDef =>
        simp only [Option.some.injEq] at rowAt
        subst rowAt originAt rowAtDef
        refine ⟨id, ?_, _, _, rfl, rfl, rfl, rfl⟩
        refine Apply.accepted ?_ (Allocations.row needs rfl single)
          (Success.requestNew rfl unusedKey rfl rfl)
        intro error failure
        cases failure with
        | invalid bad => exact noFail _ (Fails.invalid bad)
        | binding bad => exact noFail _ (Fails.binding bad)
        | basis bad => exact bad
        | missingLookup same => cases same
        | missingCheck same => cases same
        | missingRow same => cases same
        | missingAdmissionRow same => cases same
        | rowCAS same => cases same
        | entryCAS same => cases same
        | admissionRowCAS same => cases same
        | duplicateEntry same => cases same
        | entryExhausted same => cases same
        | duplicateReceipt same => cases same
        | intent same other differs => exact noFail _ (Fails.intent same other differs)
        | owner bad => exact bad trivial
        | entropy allocated' =>
          cases allocated' with
          | firstFailure _ failed => cases (FvapiProof.Store.Model.allocateUnique single failed).1
          | secondFailure _ noAnswer _ _ => simp [needsAnswer] at noAnswer
        | collision allocated' =>
          cases allocated' with
          | firstFailure _ failed => cases (FvapiProof.Store.Model.allocateUnique single failed).1
          | secondFailure _ noAnswer _ _ => simp [needsAnswer] at noAnswer
        | overflow allocated' succeeded overflowing =>
          cases allocated' with
          | none noRow _ => simp [needs] at noRow
          | answer _ noAnswer _ => simp [needsAnswer] at noAnswer
          | both _ noAnswer _ _ => simp [needsAnswer] at noAnswer
          | row _ _ chosen =>
            have same := (FvapiProof.Store.Model.allocateUnique single chosen).1
            simp only [Except.ok.injEq] at same
            subst same
            cases succeeded with
            | requestReplay replayed _ _ => simp [requestReplay, replayed] at unkeyed
            | requestNew rowAt' _ originAt' rowAtDef' =>
              simp only [Option.some.injEq] at rowAt'
              subst rowAt' originAt' rowAtDef'
              exact noFail _ (Fails.overflow alloc₀ succ₀ overflowing)

/-! Generic facts normalization: `Success` reads `facts.now`, `ids.row` + `ids.answer` alone and
every guard reads `facts.now` alone ⇒ canonical facts = (now, the allocated ids as entropy). -/

/-- The allocated ids, row first, as the entropy that reproduces them. -/
def entropyOf (ids : Selection) : List Entropy :=
  (ids.row.toList ++ ids.answer.toList).map Entropy.candidate

theorem successTransfer {s : State} {f f' : Facts} {ids ids' : Selection} {c : Command}
    {next : State} {result : Result} (success : Success s f ids c next result)
    (now : f'.now = f.now) (row : ids'.row = ids.row) (answer : ids'.answer = ids.answer) :
    Success s f' ids' c next result := by
  cases success with
  | requestNew h₁ h₂ h₃ h₄ =>
    exact Success.requestNew (by rw [row]; exact h₁) h₂ h₃ (by rw [now]; exact h₄)
  | requestReplay h₁ h₂ h₃ => exact Success.requestReplay h₁ h₂ h₃
  | lookupHit h₁ h₂ h₃ h₄ =>
    exact Success.lookupHit h₁ h₂ (by rw [answer]; exact h₃) (by rw [now]; exact h₄)
  | missNew h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    exact Success.missNew h₁ h₂ (by rw [row]; exact h₃) (by rw [answer]; exact h₄) h₅
      (by rw [now]; exact h₆) (by rw [now]; exact h₇)
  | missCoalesce h₁ h₂ h₃ h₄ h₅ =>
    exact Success.missCoalesce h₁ h₂ (by rw [answer]; exact h₃) (by rw [now]; exact h₄)
      (by rw [now]; exact h₅)
  | check h₁ h₂ h₃ => exact Success.check (by rw [answer]; exact h₁) (by rw [now]; exact h₂) h₃
  | update h₁ h₂ => exact Success.update h₁ (by rw [now]; exact h₂)
  | admit h₁ => exact Success.admit (by rw [now]; exact h₁)
  | issue => exact Success.issue
  | failure => exact Success.failure
  | provisionNew h₁ => exact Success.provisionNew h₁
  | provisionExisting h₁ => exact Success.provisionExisting h₁
  | noop => exact Success.noop

theorem wellFormedNow {f f' : Facts} (now : f'.now = f.now) (c : Command) :
    commandWellFormed f' c ↔ commandWellFormed f c := by
  cases c <;> simp only [commandWellFormed, now]

theorem structureNow {s : State} {f f' : Facts} (now : f'.now = f.now) (c : Command) :
    commandStructure s f' c ↔ commandStructure s f c := by
  cases c <;> simp only [commandStructure, UpdateStructure, now]

/-- The original allocation's ids, alone as entropy, allocate exactly those ids (deterministic). -/
theorem allocationsCanonical {s : State} {c : Command} {f : Facts} {ids : Selection}
    (allocated : Allocations s c f (.ok ids)) (now : Nat) :
    Allocations s c ⟨now, entropyOf ids⟩ (.ok ⟨ids.row, ids.answer, []⟩) ∧
      ∀ r, Allocations s c ⟨now, entropyOf ids⟩ r → r = .ok ⟨ids.row, ids.answer, []⟩ := by
  cases allocated with
  | none noRow noAnswer =>
    refine ⟨Allocations.none noRow noAnswer, ?_⟩
    intro r other
    cases other with
    | none => rfl
    | row needs => simp [noRow] at needs
    | answer _ needs => simp [noAnswer] at needs
    | both needs => simp [noRow] at needs
    | firstFailure needs => simp [noRow, noAnswer] at needs
    | secondFailure needs => simp [noRow] at needs
  | @row id rest needs noAnswer chosen =>
    obtain ⟨hex, unused⟩ := allocateFresh chosen
    have single : Allocate (allocatedIds s) 8 [.candidate id] (.ok id) [] :=
      Allocate.fresh (by decide) hex unused
    refine ⟨Allocations.row needs noAnswer single, ?_⟩
    intro r other
    cases other with
    | none noRow => simp [needs] at noRow
    | row _ _ again =>
      have same := (FvapiProof.Store.Model.allocateUnique single again)
      simp only [Except.ok.injEq] at same
      rw [same.1, same.2]
    | answer _ needs' => simp [noAnswer] at needs'
    | both _ needs' => simp [noAnswer] at needs'
    | firstFailure _ failed => cases (FvapiProof.Store.Model.allocateUnique single failed).1
    | secondFailure _ needs' => simp [noAnswer] at needs'
  | @answer id rest noRow needs chosen =>
    obtain ⟨hex, unused⟩ := allocateFresh chosen
    have single : Allocate (allocatedIds s) 8 [.candidate id] (.ok id) [] :=
      Allocate.fresh (by decide) hex unused
    refine ⟨Allocations.answer noRow needs single, ?_⟩
    intro r other
    cases other with
    | none _ noAnswer => simp [needs] at noAnswer
    | row needs' => simp [noRow] at needs'
    | answer _ _ again =>
      have same := (FvapiProof.Store.Model.allocateUnique single again)
      simp only [Except.ok.injEq] at same
      rw [same.1, same.2]
    | both needs' => simp [noRow] at needs'
    | firstFailure _ failed => cases (FvapiProof.Store.Model.allocateUnique single failed).1
    | secondFailure needs' => simp [noRow] at needs'
  | @both rowId answerId rest remaining needsRow' needsAnswer' first second =>
    obtain ⟨rowHex, rowUnused⟩ := allocateFresh first
    obtain ⟨answerHex, answerUnused⟩ := allocateFresh second
    have firstSingle : Allocate (allocatedIds s) 8 [.candidate rowId, .candidate answerId]
        (.ok rowId) [.candidate answerId] := Allocate.fresh (by decide) rowHex rowUnused
    have secondSingle : Allocate (rowId :: allocatedIds s) 8 [.candidate answerId]
        (.ok answerId) [] := Allocate.fresh (by decide) answerHex answerUnused
    refine ⟨Allocations.both needsRow' needsAnswer' firstSingle secondSingle, ?_⟩
    intro r other
    cases other with
    | none noRow => simp [needsRow'] at noRow
    | row _ noAnswer => simp [needsAnswer'] at noAnswer
    | answer noRow => simp [needsRow'] at noRow
    | both _ _ first' second' =>
      have same₁ := (FvapiProof.Store.Model.allocateUnique firstSingle first')
      simp only [Except.ok.injEq] at same₁
      obtain ⟨rfl, rfl⟩ := same₁
      have same₂ := (FvapiProof.Store.Model.allocateUnique secondSingle second')
      simp only [Except.ok.injEq] at same₂
      rw [same₂.1, same₂.2]
    | firstFailure _ failed => cases (FvapiProof.Store.Model.allocateUnique firstSingle failed).1
    | secondFailure _ _ first' failed =>
      have same₁ := (FvapiProof.Store.Model.allocateUnique firstSingle first')
      simp only [Except.ok.injEq] at same₁
      obtain ⟨rfl, rfl⟩ := same₁
      cases (FvapiProof.Store.Model.allocateUnique secondSingle failed).1

/-- An accepted step's parts re-run from canonical facts (same now, its allocated ids as
entropy) with the same after-state + result. -/
theorem applyCanonicalOf {s next : State} {c : Command} {f : Facts} {ids : Selection}
    {result : Result} (noFail : ∀ e, ¬ Fails structuralPolicy s c f e)
    (allocation : Allocations s c f (.ok ids)) (success : Success s f ids c next result) :
    Apply structuralPolicy s c ⟨f.now, entropyOf ids⟩ next (.ok result) := by
  obtain ⟨canonical, determined⟩ := allocationsCanonical allocation f.now
  refine Apply.accepted ?_ canonical (successTransfer success rfl rfl rfl)
  intro error failure
  cases failure with
  | invalid bad =>
    apply noFail _ (Fails.invalid ?_)
    rcases bad with bad | bad
    · exact Or.inl fun good => bad ((wellFormedNow rfl c).mpr good)
    · exact Or.inr fun good => bad ((structureNow rfl c).mpr good)
  | binding bad => exact noFail _ (Fails.binding bad)
  | basis bad => exact noFail _ (Fails.basis bad)
  | missingLookup h₁ h₂ h₃ => exact noFail _ (Fails.missingLookup h₁ h₂ h₃)
  | missingCheck h₁ h₂ => exact noFail _ (Fails.missingCheck h₁ h₂)
  | missingRow h₁ h₂ => exact noFail _ (Fails.missingRow h₁ h₂)
  | missingAdmissionRow h₁ h₂ h₃ => exact noFail _ (Fails.missingAdmissionRow h₁ h₂ h₃)
  | rowCAS h₁ h₂ h₃ => exact noFail _ (Fails.rowCAS h₁ h₂ h₃)
  | entryCAS h₁ h₂ => exact noFail _ (Fails.entryCAS h₁ h₂)
  | admissionRowCAS h₁ h₂ h₃ h₄ => exact noFail _ (Fails.admissionRowCAS h₁ h₂ h₃ h₄)
  | duplicateEntry h₁ h₂ h₃ => exact noFail _ (Fails.duplicateEntry h₁ h₂ h₃)
  | entryExhausted h₁ h₂ => exact noFail _ (Fails.entryExhausted h₁ h₂)
  | duplicateReceipt h₁ h₂ => exact noFail _ (Fails.duplicateReceipt h₁ h₂)
  | intent h₁ h₂ h₃ => exact noFail _ (Fails.intent h₁ h₂ h₃)
  | owner bad => exact noFail _ (Fails.owner bad)
  | entropy allocated => cases determined _ allocated
  | collision allocated => cases determined _ allocated
  | overflow allocated succeeded overflowing =>
    have same := determined _ allocated
    simp only [Except.ok.injEq] at same
    subst same
    exact noFail _ (Fails.overflow allocation (successTransfer succeeded rfl rfl rfl)
      overflowing)

/-- Any accepted step re-runs from canonical facts (same now, its allocated ids as entropy)
with the same after-state + result. -/
theorem applyCanonicalFacts {s next : State} {c : Command} {f : Facts} {result : Result}
    (applied : Apply structuralPolicy s c f next (.ok result)) :
    ∃ ids, Allocations s c f (.ok ids) ∧
      Apply structuralPolicy s c ⟨f.now, entropyOf ids⟩ next (.ok result) := by
  cases applied with
  | accepted noFail allocation success =>
    exact ⟨_, allocation, applyCanonicalOf noFail allocation success⟩

/-- A no-allocation step whose guards transfer and whose `Success` ignores facts re-runs from any
transferred facts (issue/provision at ⟨0, []⟩, semantic-failure at ⟨received, []⟩). -/
theorem applyFactsFree {s next : State} {c : Command} {f f' : Facts} {result : Result}
    (applied : Apply structuralPolicy s c f next (.ok result))
    (noRow : needsRow s c = false) (noAnswer : needsAnswer c = false)
    (wf : commandWellFormed f c → commandWellFormed f' c)
    (cs : commandStructure s f c → commandStructure s f' c)
    (free : ∀ (g g' : Facts) (ids ids' : Selection) (n : State) (r : Result),
      Success s g ids c n r → Success s g' ids' c n r) :
    Apply structuralPolicy s c f' next (.ok result) := by
  cases applied with
  | accepted noFail allocation success =>
    have wellFormed : commandWellFormed f c :=
      Classical.byContradiction fun bad => noFail _ (Fails.invalid (Or.inl bad))
    have structured : commandStructure s f c :=
      Classical.byContradiction fun bad => noFail _ (Fails.invalid (Or.inr bad))
    refine Apply.accepted ?_ (Allocations.none noRow noAnswer) (free _ _ _ _ _ _ success)
    intro error failure
    cases failure with
    | invalid bad =>
      rcases bad with bad | bad
      · exact bad (wf wellFormed)
      · exact bad (cs structured)
    | binding bad => exact noFail _ (Fails.binding bad)
    | basis bad => exact noFail _ (Fails.basis bad)
    | missingLookup h₁ h₂ h₃ => exact noFail _ (Fails.missingLookup h₁ h₂ h₃)
    | missingCheck h₁ h₂ => exact noFail _ (Fails.missingCheck h₁ h₂)
    | missingRow h₁ h₂ => exact noFail _ (Fails.missingRow h₁ h₂)
    | missingAdmissionRow h₁ h₂ h₃ => exact noFail _ (Fails.missingAdmissionRow h₁ h₂ h₃)
    | rowCAS h₁ h₂ h₃ => exact noFail _ (Fails.rowCAS h₁ h₂ h₃)
    | entryCAS h₁ h₂ => exact noFail _ (Fails.entryCAS h₁ h₂)
    | admissionRowCAS h₁ h₂ h₃ h₄ => exact noFail _ (Fails.admissionRowCAS h₁ h₂ h₃ h₄)
    | duplicateEntry h₁ h₂ h₃ => exact noFail _ (Fails.duplicateEntry h₁ h₂ h₃)
    | entryExhausted h₁ h₂ => exact noFail _ (Fails.entryExhausted h₁ h₂)
    | duplicateReceipt h₁ h₂ => exact noFail _ (Fails.duplicateReceipt h₁ h₂)
    | intent h₁ h₂ h₃ => exact noFail _ (Fails.intent h₁ h₂ h₃)
    | owner bad => exact noFail _ (Fails.owner bad)
    | entropy allocated' =>
      cases allocated' with
      | firstFailure needs => simp [noRow, noAnswer] at needs
      | secondFailure needs => simp [noRow] at needs
    | collision allocated' =>
      cases allocated' with
      | firstFailure needs => simp [noRow, noAnswer] at needs
      | secondFailure needs => simp [noRow] at needs
    | overflow _ succeeded overflowing =>
      exact noFail _ (Fails.overflow (Allocations.none noRow noAnswer)
        (free _ _ _ _ _ _ succeeded) overflowing)

theorem issueCanonical {s next : State} {caller : String} {receipt : Fvapi.Json.Value} {f : Facts}
    {result : Result}
    (applied : Apply structuralPolicy s (.issue caller receipt) f next (.ok result)) :
    Apply structuralPolicy s (.issue caller receipt) ⟨0, []⟩ next (.ok result) :=
  applyFactsFree applied rfl rfl id id fun _ _ _ _ _ _ success => by
    cases success
    exact Success.issue

theorem provisionCanonical {s next : State} {caller : String} {ref : AnyRecordRef} {f : Facts}
    {result : Result}
    (applied : Apply structuralPolicy s (.provision caller ref) f next (.ok result)) :
    Apply structuralPolicy s (.provision caller ref) ⟨0, []⟩ next (.ok result) :=
  applyFactsFree applied rfl rfl id id fun _ _ _ _ _ _ success => by
    cases success with
    | provisionNew fresh => exact Success.provisionNew fresh
    | provisionExisting present => exact Success.provisionExisting present

/-- An accepted semantic failure's basis is the recomputed prestate basis (ValidAt fixes store +
decision operation; the failure guard fixes operation, catalog + prefix generation). -/
theorem failureBasis {s next : State} {r : SemanticFailure} {f : Facts} {result : Result}
    (applied : Apply structuralPolicy s (.semanticFailure r) f next (.ok result)) :
    r.basis = ⟨s.store, prefixGeneration s s.counters.operation, s.counters.operation,
      s.counters.operation, s.counters.catalog⟩ := by
  cases applied with
  | accepted noFail _ _ =>
    have guard : ¬ basisInvalid s (.semanticFailure r) := fun bad => noFail _ (Fails.basis bad)
    simp only [basisInvalid, Classical.not_not] at guard
    obtain ⟨⟨store, decision, _⟩, operation, catalog, generation⟩ := guard
    cases basis : r.basis
    rw [basis] at store decision operation catalog generation
    simp_all

theorem failureCanonical {s next : State} {r : SemanticFailure} {f : Facts} {result : Result}
    (applied : Apply structuralPolicy s (.semanticFailure r) f next (.ok result)) :
    Apply structuralPolicy s (.semanticFailure r) ⟨r.context.received, []⟩ next (.ok result) := by
  refine applyFactsFree applied rfl rfl ?_ id fun _ _ _ _ _ _ success => by
    cases success
    exact Success.failure
  rintro ⟨contextValid, allowed, status, route, _⟩
  exact ⟨contextValid, allowed, status, route, contextValid.2.1⟩

/-- A rowless admission never stores its attempt (`Success.admit` rows = []): the canonical
witness drops it, same guards + after-state. -/
theorem admitCanonical {s next : State} {a : Admission} {f : Facts} {result : Result}
    (applied : Apply structuralPolicy s (.admit a) f next (.ok result)) (rowless : a.row = none) :
    Apply structuralPolicy s (.admit { a with attempt := none }) f next (.ok result) := by
  cases applied with
  | accepted noFail allocation success =>
    have wellFormed : commandWellFormed f (.admit a) :=
      Classical.byContradiction fun bad => noFail _ (Fails.invalid (Or.inl bad))
    have structured : commandStructure s f (.admit a) :=
      Classical.byContradiction fun bad => noFail _ (Fails.invalid (Or.inr bad))
    have back : ∀ (ids ids' : Selection) (n : State) (r : Result),
        Success s f ids (.admit { a with attempt := none }) n r →
          Success s f ids' (.admit a) n r := by
      intro ids ids' n r succeeded
      cases succeeded with
      | admit rows =>
        rcases rows with ⟨_, rfl⟩ | ⟨_, _, _, some, _, _⟩
        · exact Success.admit (Or.inl ⟨rowless, rfl⟩)
        · simp [rowless] at some
    have forward : ∀ (ids ids' : Selection) (n : State) (r : Result),
        Success s f ids (.admit a) n r →
          Success s f ids' (.admit { a with attempt := none }) n r := by
      intro ids ids' n r succeeded
      cases succeeded with
      | admit rows =>
        rcases rows with ⟨_, rfl⟩ | ⟨_, _, _, some, _, _⟩
        · exact Success.admit (Or.inl ⟨rowless, rfl⟩)
        · simp [rowless] at some
    refine Apply.accepted ?_ (Allocations.none rfl rfl) (forward _ _ _ _ success)
    intro error failure
    cases failure with
    | invalid bad =>
      rcases bad with bad | bad
      · exact bad wellFormed
      · apply bad
        obtain ⟨received, admitted, at_ms, entry, _⟩ := structured
        exact ⟨received, admitted, at_ms, entry, by simp [rowless]⟩
    | binding bad => exact noFail _ (Fails.binding bad)
    | basis bad => exact bad
    | missingLookup same => cases same
    | missingCheck same => cases same
    | missingRow same => cases same
    | missingAdmissionRow same row _ =>
      cases same
      simp [rowless] at row
    | rowCAS same => cases same
    | entryCAS same conflict =>
      cases same
      exact noFail _ (Fails.entryCAS rfl conflict)
    | admissionRowCAS same row _ _ =>
      cases same
      simp [rowless] at row
    | duplicateEntry same bound present =>
      cases same
      exact noFail _ (Fails.duplicateEntry rfl bound present)
    | entryExhausted same exhausted =>
      cases same
      exact noFail _ (Fails.entryExhausted rfl exhausted)
    | duplicateReceipt same => cases same
    | intent same => cases same
    | owner bad => exact bad trivial
    | entropy allocated' =>
      cases allocated' with
      | firstFailure needs => simp [needsRow, needsAnswer] at needs
      | secondFailure needs => simp [needsRow] at needs
    | collision allocated' =>
      cases allocated' with
      | firstFailure needs => simp [needsRow, needsAnswer] at needs
      | secondFailure needs => simp [needsRow] at needs
    | overflow _ succeeded overflowing =>
      exact noFail _ (Fails.overflow (Allocations.none rfl rfl) (back _ _ _ _ succeeded)
        overflowing)

end FvapiProof.Store.StartupWitness
