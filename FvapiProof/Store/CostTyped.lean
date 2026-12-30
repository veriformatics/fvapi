import FvapiProof.Store.Cost
import FvapiProof.Store.SurfacePrivate
import FvapiRef.Store.CostTyped
import Fvapi.Store.Apply
import FvapiRef.Store.Apply

open private Fvapi.Store.typedProposal Fvapi.Store.missing Fvapi.Store.conflicts
  Fvapi.Store.mismatchedIntent Fvapi.Store.propose Fvapi.Store.overflowing
  from FvapiRef.Store.Apply

/-! E-A40 slice 1b: the request-arm twin computes `typedProposal`'s result (erasure) and its
charged objects stay within a closed bound linear in the state lists, the entropy tape and the
command's own validation charge (computed exactly by an analyzer from the command alone). -/
namespace FvapiProof.Store.CostTyped

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost FvapiProof.Store.Cost

/-! ### Erasure -/

theorem proposeRequest_eq (s : State) (context : Context) (intent : Intent)
    (key : Option String) (facts : Facts) (ids : Selection) :
    proposeRequest s context intent key facts ids =
      Fvapi.Store.propose s (.request context intent key) facts ids := rfl

theorem overflowCheck_eq (next : State) (command : Command) :
    overflowCheck next command = Fvapi.Store.overflowing next command := rfl

theorem typedRequestTwin_result (policy : OwnerPolicy) (state : State) (context : Context)
    (intent : Intent) (key : Option String) (facts : Facts) :
    (typedRequestTwin policy state context intent key facts).1 =
      Fvapi.Store.typedProposal policy state (.request context intent key) facts := by
  unfold typedRequestTwin Fvapi.Store.typedProposal
  by_cases h₁ : facts.Valid
  · by_cases h₂ : commandWellFormed facts (.request context intent key)
    · by_cases h₃ : commandStructure state facts (.request context intent key)
      · by_cases h₄ : callerBindings state (.request context intent key)
        · by_cases h₅ : (requestReplay state context key).any
              (fun origin => origin.intent != some intent) = true
          · simp [h₁, h₂, h₃, h₄, h₅, Fvapi.Store.missing, Fvapi.Store.conflicts,
              Fvapi.Store.mismatchedIntent, basisInvalid]
          · rcases allocated : allocateCommand state (.request context intent key) facts with
              ⟨allocation, remaining⟩
            cases allocation with
            | error error =>
              simp [h₁, h₂, h₃, h₄, h₅, allocated, Fvapi.Store.missing, Fvapi.Store.conflicts,
                Fvapi.Store.mismatchedIntent, basisInvalid, ownerAllowed]
            | ok ids =>
              rcases proposed : Fvapi.Store.propose state (.request context intent key) facts ids
                with error | ⟨next, result⟩
              · simp [h₁, h₂, h₃, h₄, h₅, allocated, proposed, proposeRequest_eq,
                  Fvapi.Store.missing, Fvapi.Store.conflicts, Fvapi.Store.mismatchedIntent,
                  basisInvalid, ownerAllowed]
              · cases overflow : Fvapi.Store.overflowing next (.request context intent key) <;>
                  simp [h₁, h₂, h₃, h₄, h₅, allocated, proposed, overflow, proposeRequest_eq,
                    overflowCheck_eq, Fvapi.Store.missing, Fvapi.Store.conflicts,
                    Fvapi.Store.mismatchedIntent, basisInvalid, ownerAllowed]
        · simp [h₁, h₂, h₃, h₄]
      · simp [h₁, h₂, h₃]
    · simp [h₁, h₂]
  · simp [h₁]

/-! ### Component bounds -/

theorem scanCharge_objects_le {α : Type} (f : α → Charge) (continues : α → Bool) (k : Nat)
    (each : ∀ x, (f x).objects ≤ k) :
    ∀ xs : List α, (scanCharge f continues xs).objects ≤ k * xs.length
  | [] => by simp [scanCharge]
  | x :: xs => by
    have tail := scanCharge_objects_le f continues k each xs
    have head := each x
    simp only [scanCharge, add_objects, List.length_cons]
    split
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; (try dsimp only) <;> omega

theorem replayCharge_le (s : State) (context : Context) (key : Option String) :
    (replayCharge s context key).objects ≤ s.origins.length + 1 := by
  cases key with
  | none => simp [replayCharge]
  | some k =>
    simp only [replayCharge, idempotentCharge, add_objects, Hist.length, s.origins.size_eq]
    have scan := scanCharge_objects_le
      (fun o => if o.caller == context.actor.caller && o.kind == .request then ctor 1 else {})
      (fun o => !(o.caller == context.actor.caller && o.kind == .request &&
        o.idempotency == some k)) 1 (fun o => by split <;> simp) s.origins.newest
    split <;> (try simp only [ctor_objects]) <;> (try dsimp only) <;> omega

theorem mismatchCharge_le (s : State) (context : Context) (intent : Intent)
    (key : Option String) :
    (mismatchCharge s context intent key).objects ≤ s.origins.length + 1 := by
  have replay := replayCharge_le s context key
  simp only [mismatchCharge, add_objects]
  split
  · split
    · split <;> simp [closure, heap] <;> omega
    · (try dsimp only) <;> omega
  · (try dsimp only) <;> omega

theorem latestRowCharge_le (s : State) (caller id : String) :
    (latestRowCharge s caller id).objects ≤ s.revisions.length + 1 := by
  simp only [latestRowCharge, add_objects, append, times_objects, cell_objects]
  split <;> (try simp only [ctor_objects]) <;> (try dsimp only) <;> omega

theorem stringData_objects (s : String) : (stringData s).objects = s.length := by
  simp [stringData]

theorem allocateCharge_le (used : List String) :
    ∀ (n : Nat) (tape : List Entropy),
      (allocateCharge used n tape).objects ≤ tapeChars tape + 3 * (n + 1)
  | 0, _ => by simp only [allocateCharge, ctor_objects]; omega
  | _ + 1, [] => by simp only [allocateCharge, ctor_objects]; omega
  | _ + 1, .unavailable :: _ => by simp only [allocateCharge, ctor_objects]; omega
  | budget + 1, .candidate candidate :: rest => by
    have tail := allocateCharge_le used budget rest
    have data : (if candidate.utf8ByteSize = 32 then stringData candidate else {}).objects ≤
        candidate.length := by
      split
      · simp [stringData_objects]
      · simp
    have chars : tapeChars (.candidate candidate :: rest) = candidate.length + tapeChars rest := by
      simp [tapeChars]
    rw [chars]
    simp only [allocateCharge, add_objects]
    generalize (if candidate.utf8ByteSize = 32 then stringData candidate else {}) = d at data ⊢
    split
    · simp only [ctor_objects]; omega
    · split
      · split
        · simp only [ctor_objects]; omega
        · omega
      · simp only [add_objects, ctor_objects]; omega

theorem allocateRequestCharge_le (s : State) (context : Context) (key : Option String)
    (facts : Facts) :
    (allocateRequestCharge s context key facts).objects ≤
      2 * s.origins.length + s.answers.length + 1 + tapeChars facts.entropy + 34 := by
  have replay := replayCharge_le s context key
  have allocated := allocateCharge_le (allocatedIds s) 8 facts.entropy
  simp only [allocateRequestCharge, add_objects, times_objects, cell_objects]
  split
  · split <;> simp only [add_objects, ctor_objects] at * <;> omega
  · simp only [add_objects, ctor_objects]; omega

/-- Σ of the copied state-list lengths (`extend`'s 1a bound). -/
theorem proposeRequestCharge_le (s : State) (context : Context) (intent : Intent)
    (key : Option String) (ids : Selection) :
    (proposeRequestCharge s context intent key ids).objects ≤
      2 * s.origins.length + s.revisions.length + stateSize s + 70 := by
  have replay := replayCharge_le s context key
  simp only [proposeRequestCharge, add_objects]
  split
  · rename_i origin _
    have latest := latestRowCharge_le s context.actor.caller origin.id
    split
    · have extended := extendCost_objects_le s
        [auditFor s context "request" 202 "replay"] [] [] [] [] [] [] []
      simp only [add_objects, ctor_objects, cell_objects, List.length_cons, List.length_nil]
        at *
      omega
    · (try simp only [add_objects]) <;> (try dsimp only) <;> omega
  · split
    · rename_i id _
      have extended := extendCost_objects_le s [auditFor s context "request" 202 "queued"]
        [newOrigin s context id .request (intentKeys intent) (some intent) key]
        [firstRow s (newOrigin s context id .request (intentKeys intent) (some intent) key) 0]
        [] [] [] [] []
      simp only [add_objects, ctor_objects, cell_objects, times_objects, List.length_cons,
        List.length_nil] at *
      omega
    · (try dsimp only) <;> omega

theorem attemptScan_le (rows : List Row) (continues : Row → Bool) :
    (scanCharge (fun row => times row.attempts.length cell) continues rows).objects ≤
      attemptCells rows := by
  induction rows with
  | nil => simp [scanCharge, attemptCells]
  | cons row rest ih =>
    simp only [scanCharge, add_objects, times_objects, cell_objects, attemptCells,
      List.map_cons, List.sum_cons] at ih ⊢
    split <;> (try dsimp only) <;> omega

theorem overflowCharge_le (next : State) (command : Command) :
    (overflowCharge next command).objects ≤ attemptCells next.revisions.newest + 23 := by
  have scan := attemptScan_le next.revisions.newest
    (fun row => !decide (maxNumber < attemptCount row.attempts))
  simp only [overflowCharge, add_objects, times_objects, ctor_objects, cell_objects]
  split <;> (try simp only [ctor_objects]) <;> (try dsimp only) <;> omega

private theorem push_nil_newest {α : Type} (h : Hist α) : (h ++ ([] : List α)).newest = h.newest :=
  rfl

private theorem push_one_newest {α : Type} (h : Hist α) (x : α) :
    (h ++ [x]).newest = x :: h.newest := rfl

/-- A proposed request appends no attempts (replay: no row; created: a fresh row). -/
theorem proposeRequest_attempts {s : State} {context : Context} {intent : Intent}
    {key : Option String} {facts : Facts} {ids : Selection} {next : State} {result : Result}
    (proposed : proposeRequest s context intent key facts ids = .ok (next, result)) :
    attemptCells next.revisions.newest = attemptCells s.revisions.newest := by
  unfold proposeRequest at proposed
  split at proposed
  · rename_i origin _
    cases found : latestRow s context.actor.caller origin.id with
    | none => simp [found, require, bind, Except.bind] at proposed
    | some row =>
      simp only [found, require, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at proposed
      obtain ⟨rfl, -⟩ := proposed
      simp only [extend, attemptCells, push_nil_newest]
  · cases row : ids.row with
    | none => simp [row, require, bind, Except.bind] at proposed
    | some id =>
      simp only [row, require, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at proposed
      obtain ⟨rfl, -⟩ := proposed
      simp [extend, attemptCells, firstRow, push_one_newest, Hist.length, Hist.empty]

/-! ### Closed bound -/

theorem typedRequestTwin_objects_le (policy : OwnerPolicy) (state : State) (context : Context)
    (intent : Intent) (key : Option String) (facts : Facts) :
    (typedRequestTwin policy state context intent key facts).2.objects ≤
      requestBound state context intent key facts := by
  have replay := replayCharge_le state context key
  have mismatch := mismatchCharge_le state context intent key
  have allocate := allocateRequestCharge_le state context key facts
  have member : (memberCharge context.content "caller_id").objects ≤ 1 := by
    unfold memberCharge
    split <;> simp
  unfold typedRequestTwin requestBound
  by_cases h₁ : facts.Valid
  · by_cases h₂ : commandWellFormed facts (.request context intent key)
    · by_cases h₃ : commandStructure state facts (.request context intent key)
      · by_cases h₄ : callerBindings state (.request context intent key)
        · by_cases h₅ : (requestReplay state context key).any
              (fun origin => origin.intent != some intent) = true
          · simp [h₁, h₂, h₃, h₄, h₅, rejectCharge] <;>
            omega
          · rcases allocated : allocateCommand state (.request context intent key) facts with
              ⟨allocation, remaining⟩
            cases allocation with
            | error error =>
              simp [h₁, h₂, h₃, h₄, h₅, allocated, rejectCharge] <;>
              omega
            | ok ids =>
              have propose := proposeRequestCharge_le state context intent key ids
              rcases proposed : proposeRequest state context intent key facts ids with
                error | ⟨next, result⟩
              · simp [h₁, h₂, h₃, h₄, h₅, allocated, proposed, rejectCharge] <;>
                omega
              · have attempts := proposeRequest_attempts proposed
                have overflow := overflowCharge_le next (.request context intent key)
                cases overflowed : overflowCheck next (.request context intent key) <;>
                  simp [h₁, h₂, h₃, h₄, h₅, allocated, proposed, overflowed, rejectCharge] <;>
                  omega
        · simp [h₁, h₂, h₃, h₄, rejectCharge] <;>
          omega
      · simp [h₁, h₂, h₃, rejectCharge] <;>
        omega
    · simp [h₁, h₂, rejectCharge] <;>
      omega
  · simp [h₁, rejectCharge] <;>
    omega

#print axioms typedRequestTwin_result
#print axioms typedRequestTwin_objects_le

end FvapiProof.Store.CostTyped
