import Fvapi.Store.DevCommand
import Fvapi.Store.Seal
import tests.store.model.LiveCheck
import FvapiRef.Store.Apply
import FvapiRef.Store.Seal

open Fvapi.Store Fvapi.Json

private def expect (name : String) (ok : Bool) : IO Unit :=
  if ok then IO.println s!"store-resolve: {name}: PASS"
  else throw (IO.userError s!"store-resolve: {name}: FAIL")

private def must {ε α : Type} (name : String) : Except ε α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError s!"store-resolve: {name}: unexpected error")

private def sampleId (value : Char) : String := String.ofList (List.replicate 32 value)

private def limits : Limits := ⟨16, 16777216, 16777216, 16, 16777216, 8, 16777216,
  16777216, 16777216, 16, 16777216, 1000⟩

private def context (initial : CandidateData) (route : String) (now : Nat) :
    IO (CandidateData × Context × Value) := do
  let (data, empty) ← must "empty" (initial.putBlob sha256 .empty)
  let (data, captures) ← must "captures" (data.putBlob sha256 "{}".toUTF8)
  let content := Value.object [("caller_id", .str "founder"), ("route", .str route),
    ("body_mode", .str (bodyMode route)), ("captures", blobValue captures),
    ("query", blobValue empty), ("body", blobValue empty)]
  let (data, reference) ← must "content" (data.putRecord sha256 .requestContent content)
  let ctx : Context := ⟨⟨"founder", "principal", "key", empty, empty⟩, now, content⟩
  let actor := Value.object [("caller_id", .str "founder"), ("principal", .str "principal"),
    ("credential_id", .str "key"), ("scope", blobValue empty), ("policy", blobValue empty)]
  return (data, ctx, .object [("actor", actor), ("received_ms", .int now),
    ("content", refValue reference)])

private def commit (root : SealedRoot) (data : CandidateData) (command : Command)
    (now : Nat) (entropy : List Entropy := []) : IO SealedRoot := do
  let result ← must "prepare" (decideBatchPrepared structuralPolicy sha256 root.state now entropy
    data [command] (fun _ _ command =>
      (Except.ok (.ok command) : Except Unit (Except DecisionError Command)))
    (fun state => prepareRecords historyHead? "founder" sha256 state))
  if ¬ result.outcomes.all Except.isOk then throw (IO.userError "store-resolve: rejected fixture")
  let frozen ← must "seal_frozen" (sealBatch "founder" sha256 limits root result.state result.data
    now)
  let sealed ← must "seal" (sealBatchLive "founder" sha256 limits root result.state result.data now)
  unless LiveCheck.agrees root.live.contains frozen sealed && LiveCheck.exact sha256 sealed do
    throw (IO.userError "store-resolve: live seal disagrees with the frozen seal")
  return sealed

private def put (value : Value) (name : String) (replacement : Value) : Value :=
  match value with
  | .obj members => .object ((name, replacement) :: members.filter (fun pair => pair.1 != name))
  | _ => value

def main : IO Unit := do
  let genesis ← must "genesis" (sealGenesisLive "founder" sha256 (sampleId '0') 0)
  let (data, ctx, _) ← context genesis.data "lookup" 0
  let source : Basis := ⟨genesis.state.store, 0, 0, 0, 0⟩
  let missed ← commit genesis data (.lookup ⟨ctx, ⟨some "spec.synthetic", none, none⟩,
    source, 0, none, none⟩) 0 [.candidate (sampleId 'a'), .candidate (sampleId 'b')]
  let some row := latestRow missed.state "founder" (sampleId 'a') |
    throw (IO.userError "store-resolve: miss row")
  let (data, ctx, _) ← context missed.data "resolve" 1
  let resolved := Resolved.mk "synthetic statement" (missed.state.counters.request + 1)
  let root ← commit missed data (.update ⟨ctx, row.id, row.revision, "resolve", .queued,
    some resolved, none, none, none⟩) 1
  let some row := latestRow root.state "founder" row.id |
    throw (IO.userError "store-resolve: resolved row")
  let (data, ctx, rawContext) ← context root.data "decline" 2
  let retained := Value.object [("statement", .str resolved.statement),
    ("request", refValue (root.data.address (.audit resolved.request)))]
  let raw := Value.object [("type", .str "row-update"), ("context", rawContext),
    ("row", .str row.id), ("expected_revision", .int row.revision),
    ("action", .str "decline"), ("state", .str "declined"),
    ("resolved", retained), ("reason", .str "synthetic closure")]
  let decoded := DevCommand.decode root.state data raw sha256
  expect "retained_statement_and_earlier_audit" (match decoded with
    | .ok (.update update) => update.resolved == row.resolved
    | _ => false)
  let command ← must "decoded_retained_resolution" decoded
  let next ← commit root data command 2
  let some after := latestRow next.state "founder" row.id |
    throw (IO.userError "store-resolve: post row")
  expect "real_public_update_preserves_resolution" (after.resolved == some resolved &&
    after.state == .declined && after.revision == row.revision + 1)
  expect "different_statement_refused" (DevCommand.decode root.state data
    (put raw "resolved" (put retained "statement" (.str "second statement"))) sha256).isOk.not
  let audit := auditValue
    ⟨.requestContent, sha256 (encodeRecord .requestContent ctx.content),
      (encodeRecord .requestContent ctx.content).size⟩
    (auditFor root.state ctx "decline" 200 "row_updated")
  let auditBytes := encodeRecord .requestRecord audit
  let currentRef : AnyRecordRef := ⟨.requestRecord, sha256 auditBytes, auditBytes.size⟩
  expect "second_resolution_current_audit_refused" (DevCommand.decode root.state data
    (put raw "resolved" (put retained "request" (refValue currentRef))) sha256).isOk.not
  let wrongRef := { root.data.address (.audit resolved.request) with bytes := 1 }
  expect "earlier_audit_exact_size_refused" (DevCommand.decode root.state data
    (put raw "resolved" (put retained "request" (refValue wrongRef))) sha256).isOk.not
