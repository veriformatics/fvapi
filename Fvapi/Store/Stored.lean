import Fvapi.Store.DevCommand
import Fvapi.Store.Seal
import Fvapi.Store.TraversalDemand

/-! A stored generation read back: what the shipped opening (`Opening.lean`) and its reference
(`Startup.lean`) share. -/
namespace Fvapi.Store

open Fvapi.Json

namespace Startup

def graph {α : Type} : Except ReadError α := .error (.corrupt .graph)

def required {α : Type} : Option α → Except ReadError α
  | none => graph
  | some value => .ok value

def record (world : World) (value : Value) (kind : Kind) :
    Except ReadError (AnyRecordRef × Value) := do
  let some (.record ref) := objectRefOf value | graph
  if ref.kind ≠ kind then graph else return (ref, ← required (world.records ref))

def entry (value : Value) : EntryId :=
  ⟨textAt value "id", numberAt value "revision"⟩

/-- Initial authority extraction defers stream-generation checks until replay supplies their
independent state oracle. The shared directory decoder still checks every stored summary. -/
def historyValues (world : World) (head : Value) (stream : Stream) :
    Except ReadError (List Value) := do
  if ¬ HeadLocal head then graph
  else if numberAt head "count" = 0 then return []
  else
    let ref ← required (historyRef? (field head "root"))
    let directory ← required (directoryAt? 8 world stream ref)
    return directory.flatten.flatMap (blockItems world)

/-- The stored request record's typed context: actor fields + receipt time from the audit
payload, the exact content payload from its request-content record. -/
def contextOf (world : World) (effect : Value) : Except ReadError Context := do
  let (_, audit) ← record world (field effect "request") .requestRecord
  let (_, content) ← record world (field audit "content") .requestContent
  return ⟨DevCommand.actor audit, numberAt audit "received_ms", content⟩

def appendedAttempt (world : World) (old : Row) (payload : Value) :
    Except ReadError (Option Value) := do
  let items ← historyValues world (field payload "attempts") (.attempts old.caller old.id)
  match items.drop old.attempts.length with
  | [] => return none
  | [value] => return some value
  | _ => graph

def attemptAt (world : World) : Option Value → Except ReadError (Option Attempt)
  | none => .ok none
  | some reference => do
    let (_, payload) ← record world reference .rowAttempt
    let some attempt := DevCommand.attemptOf payload | graph
    return some attempt

def bindMember (world : World) (data : CandidateData) (effect : Value)
    (name : String) (kind : Kind) (logical : Value → LogicalRef) :
    Except ReadError CandidateData :=
  match member effect name with
  | none => .ok data
  | some value => do
    let (ref, payload) ← record world value kind
    data.bind (logical payload) ref

def bindReceipt (world : World) (data : CandidateData) (effect : Value) :
    Except ReadError CandidateData :=
  match member effect "receipt" with
  | none => pure data
  | some value => do
    let some (.record ref) := objectRefOf value | graph
    match ref.kind with
    | .admissionReceipt =>
      let (_, payload) ← record world value .admissionReceipt
      data.bind (.admission (entry (field payload "entry"))) ref
    | .deliveryReceipt => data.bind (.delivery (numberAt effect "operation")) ref
    | _ => graph

def bindDescriptor (data : CandidateData) (effect : Value) :
    Except ReadError CandidateData :=
  match member effect "descriptor" with
  | none => pure data
  | some value => do
    let some (.record ref) := objectRefOf value | graph
    data.bind (.descriptor ref) ref

def bindEffect (state : State) (world : World) (initial : CandidateData)
    (effect : Value) : Except ReadError CandidateData := do
  let data ← bindMember world initial effect "request" .requestRecord
    (fun _ => .audit (state.counters.request + 1))
  let data ← bindMember world data effect "origin" .rowOrigin
    (fun p => .origin (textAt p "caller_id") (textAt p "id"))
  let data ← bindMember world data effect "row" .rowRevision
    (fun p => .row (textAt p "caller_id") (textAt p "id") (numberAt p "revision"))
  let data ← bindMember world data effect "entry" .entryRevision (fun p => .entry (entry p))
  let data ← bindMember world data effect "answer" .answer
    (fun p => .answer (textAt p "caller_id") (textAt p "id"))
  let data ← bindReceipt world data effect
  bindDescriptor data effect

/-- One visited object as a root holds it, under its content's own key. -/
def retainEntry (hash : Hash) (data : CandidateData) (item : CacheEntry) :
    Except ReadError CandidateData := do
  match item.key.space with
  | .blob =>
    let (data, ref) ← data.putBlob hash item.bytes
    if objectKey (.blob ref) = item.key then pure data else graph
  | .record =>
    let .ok (.obj members) := Fvapi.Json.decode item.bytes | graph
    let some kind := kindOfName (textAt (.obj members) "kind") | graph
    let (data, ref) ← data.putRecord hash kind (field (.obj members) "payload")
    if objectKey (.record ref) = item.key then pure data else graph

/-- E-A56 P21/P23: at most one selected chunk of the checkpoint holds fewer than 512 items. -/
def chunkOccupancy (world : World) (head : Value) (kind : IndexKind) :
    Except ReadError Unit := do
  if numberAt head "count" = 0 then return ()
  let ref ← required (historyRef? (field head "root"))
  let directory ← required (directoryAt? 8 world (.checkpoint kind) ref)
  if (directory.flatten.filter fun block => block.range.count < 512).length ≤ 1 then return ()
  else graph

end Startup

/-- Startup with its closure visit frozen at an object not yet acquired (model backend). -/
structure StartupSuspended where
  current : Value
  root : AnyRecordRef
  traversal : TraversalState

inductive StartupStep where
  | need (key : ObjectKey) (suspended : StartupSuspended)
  | done (result : Except ReadError SealedRoot × List ObjectKey)

end Fvapi.Store
