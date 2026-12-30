import Fvapi.Store.DevBudget
import FvapiRef.Store.TraversalAdm

namespace Fvapi.Store.DevBudget

open Fvapi.Json

private def observedKeys (hash : Hash) (data : CandidateData) (command : Value) : List ObjectKey :=
  ((references command).flatMap fun reference =>
    (visitList hash data.observe [] [reference]).2).eraseDups

private def sourceBytes (data : CandidateData) (key : ObjectKey) : Nat :=
  match data.observe key with
  | .bytes bytes => bytes.size
  | _ => 0

private def decodedBytes (data : CandidateData) (key : ObjectKey) : Nat :=
  if key.space = .blob then 0 else
  match data.observe key with
  | .bytes bytes => match Fvapi.Json.decode bytes with
    | .ok value => valueBytes value + bytes.size
    | .error _ => bytes.size
  | _ => 0

/-- E-A19 ownership: header/attachment copies, each owned source once, each decoded command
copy separately, reference wrappers128B/key. Already selected byte buffers belong to resident
store/snapshot views; their references and decoded copies remain charged here. readFrame drops
length/framing buffers before admission, so none survive to this reservation. RSS/allocator/GC
and resident-view costs remain U4C measurements, not consequences of this abstract charge. -/
def retainedBytes (hash : Hash) (selected : List ObjectKey) (data : CandidateData)
    (frame : DevProtocol.Frame) (commands : List Value) : Nat :=
  let perCommand := commands.map (observedKeys hash data)
  -- Indexed membership + first-occurrence dedup (= `eraseDups`): List `∈` over the whole
  -- selected closure + quadratic eraseDups made each batch O(keys · history).
  let resident : Std.HashSet ObjectKey := Std.HashSet.ofList selected
  let (unique, _) := perCommand.flatten.foldl (fun (unique, seen) key =>
    if seen.contains key then (unique, seen) else (key :: unique, seen.insert key))
    (([] : List ObjectKey), ({} : Std.HashSet ObjectKey))
  let keys := unique.reverse
  let ownedSources := keys.foldl (fun total key =>
    total + if resident.contains key then 0 else sourceBytes data key) 0
  let decodedCopies := (perCommand.map fun keys =>
    (keys.map (decodedBytes data)).sum).sum
  valueBytes frame.header + (frame.attachments.map fun attachment => attachment.data.size).sum +
    ownedSources + decodedCopies + 128 * keys.length

/-! E-A54 (C3b): the guard charge F (`chargedBytes`) + the enqueue analysis charge A
(`admissionBytes`) beside the frozen legacy counter; both over an observation (the staged data, a
writer's data or an admission view). -/

/-- `observedKeys` over any observation: per root reference its closure walk, then eraseDups. -/
def keysOver (hash : Hash) (observe : ObjectObservations) (command : Value) : List ObjectKey :=
  ((references command).flatMap fun reference =>
    (visitList hash observe [] [reference]).2).eraseDups

/-- Per command: (observed keys, decoded copies, owned keys). -/
def commandCharge (hash : Hash) (observe : ObjectObservations) (command : Value) :
    List ObjectKey × Nat × List ObjectKey :=
  let keys := keysOver hash observe command
  let views := keys.map (recordView observe)
  (keys, (views.map Prod.fst).sum,
    ownedKeys observe keys (references command ++ views.flatMap Prod.snd))

/-- E-A54 guard charge F: `retainedBytes`' keys, decoded copies, wrappers + frame over `observe`,
a `resident` key's source free, a blob's stored bytes only when owned (`ownedSource`). -/
def chargedBytes (hash : Hash) (resident : Std.HashSet ObjectKey) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Value) : Nat :=
  let perCommand := commands.map (commandCharge hash observe)
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (perCommand.flatMap (·.2.2))
  let keys := ((perCommand.map (·.1)).flatten.foldl Cost.dedupStep ([], {})).1.reverse
  let sources := keys.foldl (fun total key =>
    total + if resident.contains key then 0 else ownedSource observe owned key) 0
  valueBytes frame.header + (frame.attachments.map fun attachment => attachment.data.size).sum +
    sources + (perCommand.map (·.2.1)).sum + 128 * keys.length

/-- E-A54 (3) analysis keys: `keysOver` with each root's walk = `visitAdm` (`none` = an absent
record reached). -/
def admissionKeys (hash : Hash) (view : ObjectObservations) (command : Value) :
    Option (List ObjectKey) :=
  ((references command).mapM fun reference => visitAdm hash view [reference]).map
    fun keys => keys.flatten.eraseDups

/-- Largest length an asserted reference claims at `key` (0 when none). -/
def assertedMax (asserted : List ObjectRef) (key : ObjectKey) : Nat :=
  asserted.foldl (fun longest reference =>
    if objectKey reference == key then max longest reference.bytes else longest) 0

/-- E-A54 enqueue charge A over the admission view: F's terms on the analysis keys, an absent
blob charged the largest length this command's asserted references claim for it (a mismatched
future source owns nothing, E-A54 (2)); `none` = no certified envelope ⇒ busy, no ticket. -/
def admissionBytes (hash : Hash) (resident : Std.HashSet ObjectKey) (view : ObjectObservations)
    (frame : DevProtocol.Frame) (command : Value) : Option Nat := do
  let keys ← admissionKeys hash view command
  let views := keys.map (recordView view)
  let asserted := references command ++ views.flatMap Prod.snd
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (ownedKeys view keys asserted)
  let sources := keys.foldl (fun total key => total +
    if resident.contains key then 0 else
      match view key with
      | .bytes _ => ownedSource view owned key
      | _ => if key.space == .blob then assertedMax asserted key else 0) 0
  return valueBytes frame.header +
    (frame.attachments.map fun attachment => attachment.data.size).sum + sources +
    (views.map Prod.fst).sum + 128 * keys.length

/-- E-A55 enqueue resident set: a waiting predecessor's installation may drop a selected key
before this ticket runs (E-A34) ⇒ no resident-view exclusion behind one; with none waiting, the
drain that starts with this ticket is meant to see the same selected set (no installation
between: `queue_pending`, `model_paused`), a driver invariant the proofs take as `hhead`. -/
def admissionResident (queued : Bool) (selected : List ObjectKey) : Std.HashSet ObjectKey :=
  if queued then {} else Std.HashSet.ofList selected

/-! Store walks SW-K5: F + A over a membership test, so the shipped sites test the installed
root's live set (one map lookup per charged key; the frozen sites built a hash set from the whole
selected closure per command or batch). Equal to the frozen charges at the frozen set
(`chargedBytesBy_eq`, `admissionBytesBy_eq`, `admissionResidentBy_eq`). -/

def chargedBytesBy (hash : Hash) (resident : ObjectKey → Bool) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Value) : Nat :=
  let perCommand := commands.map (commandCharge hash observe)
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (perCommand.flatMap (·.2.2))
  let keys := ((perCommand.map (·.1)).flatten.foldl Cost.dedupStep ([], {})).1.reverse
  let sources := keys.foldl (fun total key =>
    total + if resident key then 0 else ownedSource observe owned key) 0
  valueBytes frame.header + (frame.attachments.map fun attachment => attachment.data.size).sum +
    sources + (perCommand.map (·.2.1)).sum + 128 * keys.length

theorem chargedBytesBy_eq (hash : Hash) (resident : Std.HashSet ObjectKey)
    (observe : ObjectObservations) (frame : DevProtocol.Frame) (commands : List Value) :
    chargedBytesBy hash resident.contains observe frame commands =
      chargedBytes hash resident observe frame commands := rfl

def admissionBytesBy (hash : Hash) (resident : ObjectKey → Bool) (view : ObjectObservations)
    (frame : DevProtocol.Frame) (command : Value) : Option Nat := do
  let keys ← admissionKeys hash view command
  let views := keys.map (recordView view)
  let asserted := references command ++ views.flatMap Prod.snd
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (ownedKeys view keys asserted)
  let sources := keys.foldl (fun total key => total +
    if resident key then 0 else
      match view key with
      | .bytes _ => ownedSource view owned key
      | _ => if key.space == .blob then assertedMax asserted key else 0) 0
  return valueBytes frame.header +
    (frame.attachments.map fun attachment => attachment.data.size).sum + sources +
    (views.map Prod.fst).sum + 128 * keys.length

theorem admissionBytesBy_eq (hash : Hash) (resident : Std.HashSet ObjectKey)
    (view : ObjectObservations) (frame : DevProtocol.Frame) (command : Value) :
    admissionBytesBy hash resident.contains view frame command =
      admissionBytes hash resident view frame command := rfl

theorem admissionResidentBy_eq (queued : Bool) (selected : List ObjectKey) (key : ObjectKey) :
    admissionResidentBy queued (Std.HashSet.ofList selected).contains key =
      (admissionResident queued selected).contains key := by
  unfold admissionResidentBy admissionResident
  cases queued <;> simp

/-- E-A54 (1) admission view: the staged bytes first, then the expected own audits (exact bytes;
a staged key keeps its bytes). Analysis only: no staged or selected byte changes. -/
def viewOver (staged : CandidateData) (audits : List (ObjectKey × Bytes)) : ObjectObservations :=
  fun key => match staged.observe key with
    | .missing => match audits.find? (·.1 == key) with
      | some (_, bytes) => .bytes bytes
      | none => .missing
    | read => read

end Fvapi.Store.DevBudget
