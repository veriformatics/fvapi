import FvapiProof.Store.SurfacePrivate
import FvapiRef.Store.Startup
import FvapiRef.Store.Seal

open private Fvapi.Store.typedProposal Fvapi.Store.finalizeBatch from FvapiRef.Store.Apply
open private Fvapi.Store.Startup.view from FvapiRef.Store.Startup

namespace FvapiProof.Store.StartupForward

open Fvapi.Store Fvapi.Json

/-! Probe-only decision of native `CommittedState` (startup derives validity from replay). -/

private instance : DecidableEq Context := by
  intro first second
  cases first
  cases second
  simp only [Context.mk.injEq]
  infer_instance

private instance : DecidableEq Audit := by
  intro first second
  cases first
  cases second
  simp only [Audit.mk.injEq]
  infer_instance

private instance : DecidableEq Entry := by
  intro first second
  cases first
  cases second
  simp only [Entry.mk.injEq]
  infer_instance

private instance (row : Row) : Decidable row.Open := by
  unfold Row.Open
  infer_instance

private instance (event : Event) : Decidable event.Valid := by
  unfold Event.Valid
  split <;> infer_instance

private instance (state : State) : Decidable (AuthorityExact state) := by
  unfold AuthorityExact
  infer_instance

private instance (origin : Origin) : Decidable origin.Valid := by
  unfold Origin.Valid
  cases origin.kind
  · letI : Decidable (∃ intent, origin.intent = some intent ∧ intent.Valid ∧
        origin.keys = intentKeys intent ∧
        (∀ key ∈ origin.idempotency, ScalarDenotes .token (.str key))) :=
      match equal : origin.intent with
      | none => isFalse (by rintro ⟨intent, impossible, _⟩; simp at impossible)
      | some intent => decidable_of_iff (intent.Valid ∧ origin.keys = intentKeys intent ∧
          (∀ key ∈ origin.idempotency, ScalarDenotes .token (.str key))) (by simp)
    infer_instance
  · infer_instance

private instance (state : State) : Decidable (CausalBindings state) := by
  unfold CausalBindings
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

private instance (attempt : Attempt) : Decidable attempt.Valid := by
  unfold Attempt.Valid
  infer_instance

private def attemptHistoryDecidable (past : Hist Attempt) (next : List Attempt) :
    Decidable (AttemptHistoryFrom past next) :=
  match next with
  | [] => inferInstanceAs (Decidable True)
  | head :: rest => by
    letI := attemptHistoryDecidable (past ++ [head]) rest
    unfold AttemptHistoryFrom
    infer_instance

/-- The probe decides validity computably: a history's chronological view as its reversed spine
(`Hist.toList` = `newest.reverse` by definition), never the noncomputable view itself. -/
private instance (h : Hist Attempt) : Decidable (h.toList = []) :=
  decidable_of_iff (h.newest = []) (by simp [Hist.toList])

private instance (a b : Hist Attempt) : Decidable (a.toList <+: b.toList) :=
  decidable_of_iff (a.newest <:+ b.newest) (by simp [Hist.toList, List.reverse_prefix])

private instance (row : Row) : Decidable row.Valid := by
  unfold Row.Valid
  letI : Decidable (AttemptHistoryFrom Hist.empty row.attempts.toList) :=
    attemptHistoryDecidable Hist.empty row.attempts.newest.reverse
  infer_instance

private def idempotencyUnique (first second : Origin) : Decidable (∀ key,
    first.caller = second.caller → first.kind = .request → second.kind = .request →
    first.idempotency = some key → second.idempotency = some key → first = second) :=
  decidable_of_iff (first.caller = second.caller → first.kind = .request →
    second.kind = .request → first.idempotency.isSome = true →
    first.idempotency = second.idempotency → first = second) (by
      constructor
      · intro same key caller firstKind secondKind firstKey secondKey
        exact same caller firstKind secondKind (by simp [firstKey]) (firstKey.trans secondKey.symm)
      · intro same caller firstKind secondKind present equal
        cases firstKey : first.idempotency with
        | none => simp [firstKey] at present
        | some key =>
          exact same key caller firstKind secondKind firstKey (equal.symm.trans firstKey))

private instance {α : Type} (value : Option α) : Decidable (∃ item, value = some item) :=
  match value with
  | none => isFalse (by rintro ⟨item, impossible⟩; cases impossible)
  | some item => isTrue ⟨item, rfl⟩

private instance (state : State) : Decidable state.Valid := by
  unfold State.Valid
  letI (first second : Origin) := idempotencyUnique first second
  letI : Decidable (∀ first second, first ∈ currentRows state → second ∈ currentRows state →
      first.origin.kind = .miss → second.origin.kind = .miss → first.Open → second.Open →
      first.caller = second.caller → first.origin.keys = second.origin.keys →
        first.id = second.id) :=
    decidable_of_iff (∀ first ∈ currentRows state, ∀ second ∈ currentRows state,
      first.origin.kind = .miss → second.origin.kind = .miss → first.Open → second.Open →
      first.caller = second.caller → first.origin.keys = second.origin.keys → first.id = second.id)
      (by
        constructor
        · intro valid first second hf hs
          exact valid first hf second hs
        · intro valid first hf second hs
          exact valid first second hf hs)
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

private instance (state : State) : Decidable (CommittedState state) := by
  unfold CommittedState
  infer_instance

private def must {ε α : Type} (name : String) : Except ε α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError s!"startup-forward: {name}: error")

/-- Audit fixture only: invoke the actual private proposal/finalizer, not another transition.
The native probe keeps the proof-only finite-universe enumeration outside its import closure. -/
private def typedRoot (limits : Limits) (before : SealedRoot) (data : CandidateData)
    (command : Command) (facts : Facts) : IO SealedRoot := do
  let (candidate, outcome, _) :=
    Fvapi.Store.typedProposal structuralPolicy before.state command facts
  let .ok result := outcome | throw (IO.userError "startup-forward: typed rejection")
  let data ← must "prepare" (prepareRecords historyHead? before.state.founder sha256 before.state
    data candidate result)
  let (state, finalized) :=
    Fvapi.Store.finalizeBatch before.state candidate [.ok ⟨candidate, result⟩]
  let [.ok _] := finalized | throw (IO.userError "startup-forward: finalizer rejection")
  must "seal" (sealBatch before.state.founder sha256 limits before state data facts.now)

private def finalChecks (limits : Limits) (root : SealedRoot) : List (String × Bool) := Id.run do
  let (loaded, _) := visitList sha256 root.data.observe [] [.record root.reference]
  let .ok cache := loaded | return [("closure", false)]
  let world := cacheWorld cache
  let some generation := world.records root.reference | return [("generation", false)]
  let counters := Decidable.decide (textAt generation "caller_id" = root.state.founder ∧
    textAt generation "store_id" = root.state.store ∧
    numberAt generation "number" = root.state.generation ∧
    numberAt generation "last_operation" = root.state.counters.operation ∧
    numberAt generation "last_request" = root.state.counters.request ∧
    numberAt generation "last_answer" = root.state.counters.answer ∧
    numberAt generation "last_change_seq" = root.state.counters.change ∧
    numberAt generation "catalog_revision" = root.state.counters.catalog)
  let histories :=
    historyItems? root.state world (field generation "authority") .authority ==
      some (root.state.authority.map (eventValue root.data.address)) &&
    historyItems? root.state world (field generation "requests") .requests ==
      some (root.state.audits.map fun a => refValue (root.data.address (.audit a.ordinal))) &&
    historyItems? root.state world (field generation "answers") .answers ==
      some (root.state.answers.map fun a => refValue (root.data.address (.answer a.caller a.id))) &&
    historyItems? root.state world (field generation "changes") .changes ==
      some (root.state.revisions.map fun r =>
        refValue (root.data.address (.row r.caller r.id r.revision)))
  let views := indexKinds.all fun kind => (Fvapi.Store.Startup.view limits root.state root.data
    world kind (field (field generation "views") (indexName kind))).isOk
  return [("closure", true), ("counters", counters),
    ("committed", Decidable.decide (CommittedState root.state)),
    ("delivery_events", deliveryEventsExact root.state root.data.address),
    ("meaning", (root.state.authority.flatMap Event.roots).all
      (logicalMeaning root.state root.data.address world)),
    ("cross", cache.all (recordCrossValid sha256 root.state world)),
    ("structural", cache.all (structuralCallerMatches world root.state.founder)),
    ("histories", histories), ("views", views)]

/-- Probe the temporal gap between typed ReplayAuthority and per-prefix public validation. -/
def probe (limits : Limits) (before : SealedRoot) (initial : CandidateData) (context : Context)
    (entry : Entry) (admission : Value) (archive : BlobRef) (profile : AnyRecordRef) : IO Unit := do
  IO.eprintln "startup-forward: begin"
  if ¬ before.state.entries.isEmpty then throw (IO.userError "startup-forward: nonempty catalog")
  let some audit := before.state.audits.getLast? |
    throw (IO.userError "startup-forward: no retained request")
  let request := before.data.address (.audit audit.ordinal)
  let actor := audit.context.actor
  let data := initial
  let requestRetained :=
    (selectedReadPermissionBy before.live.contains (.record request)).isOk
  let receipt := Value.object [("caller_id", .str actor.caller),
    ("event", .str "reference_issued"), ("request", refValue request),
    ("entry", entryValue entry.identity), ("offered", .arr [blobValue archive]),
    ("terms", .str "provisional: internal evaluation only"), ("profile", refValue profile),
    ("principal", .str actor.principal), ("credential_id", .str actor.credential),
    ("scope", blobValue actor.scope), ("policy", blobValue actor.policy),
    ("at_ms", .int context.received)]
  let command := Command.issue actor.caller receipt
  let decision := decidePrepared structuralPolicy sha256 before.state command ⟨context.received, []⟩
    data (prepareRecords historyHead? before.state.founder sha256 before.state)
  IO.eprintln "startup-forward: public decision complete"
  let issued ← typedRoot limits before data command ⟨context.received, []⟩
  IO.eprintln "startup-forward: typed issue complete"
  let final ← typedRoot limits issued issued.data
    (.admit ⟨context, entry, 0, admission, none, none⟩) ⟨context.received, []⟩
  IO.eprintln "startup-forward: typed admission complete"
  let (opened, _) := startup sha256 limits final.current final.data.observe
  let publicRejected := match decision.1.outcome with
    | .error (.semantic .callerReference) => true | _ => false
  let startupRejected := match opened with
    | .error (.corrupt .graph) => true | _ => false
  let beforeValid := Decidable.decide (CommittedState before.state)
  let issuedValid := Decidable.decide (CommittedState issued.state)
  let finalValid := Decidable.decide (CommittedState final.state)
  let entryAfter := (entryAt final.state entry.identity).isSome
  let checks := finalChecks limits final
  IO.println (s!"startup-forward: typed_issue=true public_issue_rejected={publicRejected} " ++
    s!"request_retained={requestRetained} before_valid={beforeValid} " ++
    s!"issued_valid={issuedValid} final_valid={finalValid} " ++
    s!"entry_before=false entry_after={entryAfter} final_checks={repr checks} " ++
    s!"startup_rejected={startupRejected}")
  if ¬ (publicRejected && requestRetained && beforeValid && issuedValid && finalValid &&
      entryAfter && checks.all Prod.snd && startupRejected) then
    throw (IO.userError "startup-forward: probe premise not established")

end FvapiProof.Store.StartupForward
