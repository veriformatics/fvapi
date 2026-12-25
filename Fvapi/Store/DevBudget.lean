import Fvapi.Store.DevProtocol
import Fvapi.Store.Candidates
import Fvapi.Store.TraversalFast
import Fvapi.Store.TraversalAdm
import Fvapi.Store.TraversalRoom
import Fvapi.Store.CostInput
import Std.Data.HashSet

namespace Fvapi.Store.DevBudget

open Fvapi.Json

mutual
/-- Conservative 64-bit tagged-constructor charge, independent of configured limits. -/
private def valueBytes : Value → Nat
  | .null | .bool _ | .int _ => 24
  | .str text => 56 + text.utf8ByteSize
  | .arr values => 24 + valuesBytes values
  | .obj members => 24 + membersBytes members

private def valuesBytes : List Value → Nat
  | [] => 0
  | value :: rest => 24 + valueBytes value + valuesBytes rest

private def membersBytes : List (String × Value) → Nat
  | [] => 0
  | (key, value) :: rest => 88 + key.utf8ByteSize + valueBytes value + membersBytes rest
end

/-- `valueBytes` for E-A40's carry (its strings can hold twice their length). -/
def heldValue (value : Value) : Nat := valueBytes value

private def observedKeys (data : CandidateData) (command : Value) : List ObjectKey :=
  ((references command).flatMap fun reference =>
    (visitList sha256 data.observe [] [reference]).2).eraseDups

private def sourceBytes (data : CandidateData) (key : ObjectKey) : Nat :=
  match data.observe key with
  | .bytes bytes => bytes.length
  | _ => 0

private def decodedBytes (data : CandidateData) (key : ObjectKey) : Nat :=
  if key.space = .blob then 0 else
  match data.observe key with
  | .bytes bytes => match Fvapi.Json.decode bytes.toByteArray with
    | .ok value => valueBytes value + bytes.length
    | .error _ => bytes.length
  | _ => 0

/-- E-A19 ownership: header/attachment copies, each owned source once, each decoded command
copy separately, reference wrappers128B/key. Already selected byte buffers belong to resident
store/snapshot views; their references and decoded copies remain charged here. readFrame drops
length/framing buffers before admission, so none survive to this reservation. RSS/allocator/GC
and resident-view costs remain U4C measurements, not consequences of this abstract charge. -/
def retainedBytes (selected : List ObjectKey) (data : CandidateData)
    (frame : DevProtocol.Frame) (commands : List Value) : Nat :=
  let perCommand := commands.map (observedKeys data)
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
def keysOver (observe : ObjectObservations) (command : Value) : List ObjectKey :=
  ((references command).flatMap fun reference =>
    (visitList sha256 observe [] [reference]).2).eraseDups

/-- One decode per observed record: its decoded copy charge (`decodedBytes`) + its kind-free
payload references (`decodeRecord` returns the envelope's `payload`, whose `payloadEdges` ⊆
these: a generation drops `previous` from its members). A blob: no copy, no references. -/
def recordView (observe : ObjectObservations) (key : ObjectKey) : Nat × List ObjectRef :=
  if key.space = .blob then (0, []) else
  match observe key with
  | .bytes bytes => match Fvapi.Json.decode bytes.toByteArray with
    | .ok value =>
      let payload := field value "payload"
      (valueBytes value + bytes.length, references payload ++ match payload with
        | .obj members => referencesMembers members
        | _ => [])
    | .error _ => (bytes.length, [])
  | _ => (0, [])

/-- Stored length at `key` (0 when absent). -/
def storedLength (observe : ObjectObservations) (key : ObjectKey) : Nat :=
  match observe key with
  | .bytes bytes => bytes.length
  | _ => 0

/-- E-A54 (2) ownership witnesses of one command: the keys it observes at which one of its
asserted references claims the stored length. Per command: a batch owns a key only through a
command that reached it (a command's unread sibling edge never owns another command's read). -/
def ownedKeys (observe : ObjectObservations) (keys : List ObjectKey)
    (asserted : List ObjectRef) : List ObjectKey :=
  let read : Std.HashSet ObjectKey := Std.HashSet.ofList keys
  asserted.filterMap fun reference =>
    let key := objectKey reference
    if read.contains key && storedLength observe key == reference.bytes then some key else none

/-- A stored blob's bytes count only when owned: a length-mismatched read is a bounded length
scan of the staged list (no copy; the error carries no bytes; the walk caches nothing), so its
backing stays with the staging owner (E-A54 (2)). Records + absent keys as `sourceBytes`. -/
def ownedSource (observe : ObjectObservations) (owned : Std.HashSet ObjectKey) (key : ObjectKey) :
    Nat :=
  match observe key with
  | .bytes bytes => if key.space == .blob && !owned.contains key then 0 else bytes.length
  | _ => 0

/-- Per command: (observed keys, decoded copies, owned keys). -/
def commandCharge (observe : ObjectObservations) (command : Value) :
    List ObjectKey × Nat × List ObjectKey :=
  let keys := keysOver observe command
  let views := keys.map (recordView observe)
  (keys, (views.map Prod.fst).sum,
    ownedKeys observe keys (references command ++ views.flatMap Prod.snd))

/-- E-A54 guard charge F: `retainedBytes`' keys, decoded copies, wrappers + frame over `observe`,
a `resident` key's source free, a blob's stored bytes only when owned (`ownedSource`). -/
def chargedBytes (resident : Std.HashSet ObjectKey) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Value) : Nat :=
  let perCommand := commands.map (commandCharge observe)
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (perCommand.flatMap (·.2.2))
  let keys := ((perCommand.map (·.1)).flatten.foldl Cost.dedupStep ([], {})).1.reverse
  let sources := keys.foldl (fun total key =>
    total + if resident.contains key then 0 else ownedSource observe owned key) 0
  valueBytes frame.header + (frame.attachments.map fun attachment => attachment.data.size).sum +
    sources + (perCommand.map (·.2.1)).sum + 128 * keys.length

/-- Largest length an asserted reference claims at `key` (0 when none). -/
def assertedMax (asserted : List ObjectRef) (key : ObjectKey) : Nat :=
  asserted.foldl (fun longest reference =>
    if objectKey reference == key then max longest reference.bytes else longest) 0

/-- E-A54 (3) analysis keys: `keysOver` with each root's walk = `visitAdm` (`none` = an absent
record reached). -/
def admissionKeys (view : ObjectObservations) (command : Value) : Option (List ObjectKey) :=
  ((references command).mapM fun reference => visitAdm sha256 view [reference]).map
    fun keys => keys.flatten.eraseDups

/-- E-A54 enqueue charge A over the admission view: F's terms on the analysis keys, an absent
blob charged the largest length this command's asserted references claim for it (a mismatched
future source owns nothing, E-A54 (2)); `none` = no certified envelope ⇒ busy, no ticket. -/
def admissionBytes (resident : Std.HashSet ObjectKey) (view : ObjectObservations)
    (frame : DevProtocol.Frame) (command : Value) : Option Nat := do
  let keys ← admissionKeys view command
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

def chargedBytesBy (resident : ObjectKey → Bool) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Value) : Nat :=
  let perCommand := commands.map (commandCharge observe)
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (perCommand.flatMap (·.2.2))
  let keys := ((perCommand.map (·.1)).flatten.foldl Cost.dedupStep ([], {})).1.reverse
  let sources := keys.foldl (fun total key =>
    total + if resident key then 0 else ownedSource observe owned key) 0
  valueBytes frame.header + (frame.attachments.map fun attachment => attachment.data.size).sum +
    sources + (perCommand.map (·.2.1)).sum + 128 * keys.length

theorem chargedBytesBy_eq (resident : Std.HashSet ObjectKey) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Value) :
    chargedBytesBy resident.contains observe frame commands =
      chargedBytes resident observe frame commands := rfl

def admissionBytesBy (resident : ObjectKey → Bool) (view : ObjectObservations)
    (frame : DevProtocol.Frame) (command : Value) : Option Nat := do
  let keys ← admissionKeys view command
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

theorem admissionBytesBy_eq (resident : Std.HashSet ObjectKey) (view : ObjectObservations)
    (frame : DevProtocol.Frame) (command : Value) :
    admissionBytesBy resident.contains view frame command =
      admissionBytes resident view frame command := rfl

/-- E-A55's resident test over a membership test: behind a waiting ticket nothing is resident and
`member` is never consulted (`&&` short-circuits). -/
@[inline] def admissionResidentBy (queued : Bool) (member : ObjectKey → Bool) (key : ObjectKey) :
    Bool :=
  !queued && member key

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

/-! Store walks SW-N8 (`docs/contracts/U4A-storewalk.md` `| SW-N8 |`): F + A under the cut
`128 · U > limit` over the distinct reported keys U (F: the batch union; A: the command). Each
root keeps its own walk (a fresh cache, as `keysOver` / `admissionKeys`); the per-command keys =
keyed first-occurrence dedup (= the frozen `eraseDups`). `none` = the frozen charge exceeds
`limit` (A: or is uncertified); `some` = the frozen charge, exact (`FvapiProof.Store.N8Cut`).
The cut bounds the distinct reported keys per guard call alone: not time, memory, aliases or a
root's repeat of keys an earlier root reported. The frozen functions above stay the proofs'
oracles. -/

/-- One command's roots under the cut: `keysOver`'s list + the cut state after it. -/
def keysOverRoom (observe : ObjectObservations) (command : Value) (room : Room) :
    Option (List ObjectKey × Room) :=
  go (references command) ([], {}) room
where
  go : List ObjectRef → List ObjectKey × Std.HashSet ObjectKey → Room →
      Option (List ObjectKey × Room)
    | [], acc, room => some (acc.1.reverse, room)
    | reference :: rest, acc, room =>
      match traverseRoom sha256 observe addressKeyBudget {} [.enter reference] [] room with
      | none => none
      | some (_, reads, room) => go rest (reads.foldl Cost.dedupStep acc) room

/-- A batch's per-command keys under one cut state. -/
def keysCut (observe : ObjectObservations) :
    List Value → Room → Option (List (Value × List ObjectKey))
  | [], _ => some []
  | command :: rest, room =>
    match keysOverRoom observe command room with
    | none => none
    | some (keys, room) => (keysCut observe rest room).map ((command, keys) :: ·)

/-- `commandCharge` at given keys (at `keysOver`'s: `commandCharge`). -/
def commandChargeAt (observe : ObjectObservations) (command : Value) (keys : List ObjectKey) :
    List ObjectKey × Nat × List ObjectKey :=
  let views := keys.map (recordView observe)
  (keys, (views.map Prod.fst).sum,
    ownedKeys observe keys (references command ++ views.flatMap Prod.snd))

/-- `chargedBytesBy` over given per-command charges. -/
def chargedOf (resident : ObjectKey → Bool) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (perCommand : List (List ObjectKey × Nat × List ObjectKey)) :
    Nat :=
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (perCommand.flatMap (·.2.2))
  let keys := ((perCommand.map (·.1)).flatten.foldl Cost.dedupStep ([], {})).1.reverse
  let sources := keys.foldl (fun total key =>
    total + if resident key then 0 else ownedSource observe owned key) 0
  valueBytes frame.header + (frame.attachments.map fun attachment => attachment.data.size).sum +
    sources + (perCommand.map (·.2.1)).sum + 128 * keys.length

/-- SW-N8 guard charge F: `none` = more than `limit / 128` distinct keys reported (the frozen
charge exceeds `limit`), else the frozen charge. -/
def chargedBytesCut (limit : Nat) (resident : ObjectKey → Bool) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Value) : Option Nat :=
  (keysCut observe commands ⟨{}, limit / 128⟩).map fun pairs =>
    chargedOf resident observe frame (pairs.map fun pair =>
      commandChargeAt observe pair.1 pair.2)

/-- The F sites' test `limit < F` under the cut. -/
def chargedExceeds (limit : Nat) (resident : ObjectKey → Bool) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Value) : Bool :=
  match chargedBytesCut limit resident observe frame commands with
  | none => true
  | some charged => decide (limit < charged)

/-- `admissionKeys` under the cut: `none` = the cut, or an absent record reached. -/
def admissionKeysCut (view : ObjectObservations) (command : Value) (room : Room) :
    Option (List ObjectKey) :=
  go (references command) ([], {}) room
where
  go : List ObjectRef → List ObjectKey × Std.HashSet ObjectKey → Room →
      Option (List ObjectKey)
    | [], acc, _ => some acc.1.reverse
    | reference :: rest, acc, room =>
      match traverseAdmRoom sha256 view addressKeyBudget {} [.enter reference] [] room with
      | some (some reads, room) => go rest (reads.foldl Cost.dedupStep acc) room
      | _ => none

/-- `admissionBytesBy` at given analysis keys. -/
def admissionOf (resident : ObjectKey → Bool) (view : ObjectObservations)
    (frame : DevProtocol.Frame) (command : Value) (keys : List ObjectKey) : Nat :=
  let views := keys.map (recordView view)
  let asserted := references command ++ views.flatMap Prod.snd
  let owned : Std.HashSet ObjectKey := Std.HashSet.ofList (ownedKeys view keys asserted)
  let sources := keys.foldl (fun total key => total +
    if resident key then 0 else
      match view key with
      | .bytes _ => ownedSource view owned key
      | _ => if key.space == .blob then assertedMax asserted key else 0) 0
  valueBytes frame.header +
    (frame.attachments.map fun attachment => attachment.data.size).sum + sources +
    (views.map Prod.fst).sum + 128 * keys.length

/-- SW-N8 enqueue charge A: `some` = the frozen charge; `none` = uncertified, or more than
`limit / 128` distinct keys reported (the frozen charge exceeds `limit`). -/
def admissionBytesCut (limit : Nat) (resident : ObjectKey → Bool) (view : ObjectObservations)
    (frame : DevProtocol.Frame) (command : Value) : Option Nat :=
  (admissionKeysCut view command ⟨{}, limit / 128⟩).map
    (admissionOf resident view frame command)

end Fvapi.Store.DevBudget
