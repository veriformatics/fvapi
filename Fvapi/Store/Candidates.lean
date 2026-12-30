import Fvapi.Json.Valid
import Fvapi.Store.Graph
import Std.Data.ExtTreeMap

namespace Fvapi.Store

private abbrev ObjectAddress := Bool × String
private abbrev LogicalAddress := Nat × String × String × Nat

/-- The objects' order: blobs first, then the digests' text. -/
def addressCompare (first second : Bool × String) : Ordering :=
  if first.1 = second.1 then compare first.2 second.2
  else if first.1 then .gt else .lt

section
local instance : Ord (Bool × String) := lexOrd

theorem addressCompare_lex : addressCompare = (compare : _ → _ → Ordering) := by
  funext first second
  obtain ⟨first, a⟩ := first
  obtain ⟨second, b⟩ := second
  cases first <;> cases second <;> rfl

instance : Std.TransCmp addressCompare := by
  rw [addressCompare_lex]
  infer_instance
end

private def logicalCompare (first second : LogicalAddress) : Ordering :=
  match compare first.1 second.1 with
  | .eq => match compare first.2.1 second.2.1 with
    | .eq => match compare first.2.2.1 second.2.2.1 with
      | .eq => compare first.2.2.2 second.2.2.2
      | other => other
    | other => other
  | other => other

private def objectAddress (key : ObjectKey) : ObjectAddress :=
  (key.space == .record, key.digest.hex)

private def logicalAddress : LogicalRef → LogicalAddress
  | .entry entry => (0, entry.id, "", entry.revision)
  | .origin caller id => (1, caller, id, 0)
  | .row caller id revision => (2, caller, id, revision)
  | .audit ordinal => (3, "", "", ordinal)
  | .answer caller id => (4, caller, id, 0)
  | .admission entry => (5, entry.id, "", entry.revision)
  | .delivery operation => (6, "", "", operation)
  | .descriptor reference => (7, kindName reference.kind, reference.digest.hex, reference.bytes)

/-- Inert immutable bytes and constructor bindings, never committed membership or a verdict. The
object map is extensional: two maps with the same lookups are equal, whatever order built them. -/
structure CandidateData where
  private objects : Std.ExtTreeMap ObjectAddress Bytes addressCompare := {}
  private logical : Std.TreeMap LogicalAddress (LogicalRef × AnyRecordRef) logicalCompare := {}

def CandidateData.observe (data : CandidateData) : ObjectObservations := fun key =>
  ((data.objects.get? (objectAddress key)).map SourceRead.bytes).getD .missing

def CandidateData.address (data : CandidateData) : AddressMap := fun logical =>
  match data.logical.get? (logicalAddress logical) with
  | some (stored, reference) =>
    if stored = logical then reference else ⟨.generation, ⟨""⟩, 0⟩
  | none => ⟨.generation, ⟨""⟩, 0⟩

def CandidateData.cache (data : CandidateData) : ReadCache :=
  data.objects.toList.map fun ((record, hex), bytes) =>
    ⟨⟨if record then .record else .blob, ⟨hex⟩⟩, bytes, .black⟩

/-- Point reads keep unrelated staged orphans outside active lookup allocations. -/
def CandidateData.world (data : CandidateData) : World := {
  bytes := fun reference => data.objects.get? (objectAddress (objectKey reference))
  records := fun reference => do
    let bytes ← data.objects.get? (objectAddress (objectKey (.record reference)))
    (decodeRecord reference.kind bytes).toOption
}

def CandidateData.cacheFor (data : CandidateData) (keys : List ObjectKey) : ReadCache :=
  let ordered := keys.mergeSort fun first second =>
    match addressCompare (objectAddress first) (objectAddress second) with
    | .gt => false | _ => true
  ordered.filterMap fun key =>
    (data.objects.get? (objectAddress key)).map fun bytes => ⟨key, bytes, .black⟩

def CandidateData.objectCount (data : CandidateData) : Nat := data.objects.size

def CandidateData.byteCount (data : CandidateData) : Nat :=
  data.objects.foldl (fun count _ bytes => count + bytes.size) 0

/-- Reacquisition replaces logical bindings, while this run keeps immutable private sources. -/
def CandidateData.mergeSources (selected sources : CandidateData) :
    Except ReadError CandidateData := do
  let objects ← sources.objects.foldlM (fun objects address bytes => do
    match objects.get? address with
    | some existing =>
      if existing = bytes then return objects else throw (.corrupt .graph)
    | none => return objects.insert address bytes) selected.objects
  return { selected with objects }

/-- A pin owns only the selected physical map; unrelated staged bytes remain driver-owned. -/
def CandidateData.restrict (data : CandidateData) (keys : List ObjectKey) : CandidateData :=
  { data with objects := keys.foldl (fun objects key =>
      let address := objectAddress key
      match data.objects.get? address with
      | none => objects
      | some bytes => objects.insert address bytes) {} }

/-! Store walks SW-K1: a live set's physical backing in this map shape, so a pin's data =
the root's logical bindings over the backing (`over`, O(1), no copy). No checks: the live set
keeps the backing equal to the candidate's bytes on its keys (`LiveExact`, proof library). -/

def CandidateData.liveInsert (data : CandidateData) (key : ObjectKey) (bytes : Bytes) :
    CandidateData :=
  { data with objects := data.objects.insert (objectAddress key) bytes }

def CandidateData.liveErase (data : CandidateData) (key : ObjectKey) : CandidateData :=
  { data with objects := data.objects.erase (objectAddress key) }

/-- `data`'s logical bindings over `backing`'s objects. -/
def CandidateData.over (data backing : CandidateData) : CandidateData :=
  { data with objects := backing.objects }

def CandidateData.holds (data : CandidateData) (key : ObjectKey) : Bool :=
  data.objects.contains (objectAddress key)

/-- A digest's text, as the key of an object with it has it (cost close C5). -/
def CandidateData.heldDigest (data : CandidateData) (hex : String) : Option String :=
  match data.objects.getKey? (true, hex) with
  | some held => some held.2
  | none => (data.objects.getKey? (false, hex)).map Prod.snd

/-- `reference` with its digest's text as the object's own key has it: one copy for an object + all
that names it. -/
def CandidateData.shareRef (data : CandidateData) (reference : ObjectRef) : ObjectRef :=
  let address := objectAddress (objectKey reference)
  match data.objects.getKey? address with
  | none => reference
  | some held =>
    if held = address then match reference with
      | .blob blob => .blob { blob with digest := ⟨held.2⟩ }
      | .record record => .record { record with digest := ⟨held.2⟩ }
    else reference

/-- Startup/closure traversal emits each selected physical key once. No byte copy is made. -/
def CandidateData.selectedSize (data : CandidateData) (keys : List ObjectKey) : Nat × Nat :=
  keys.foldl (fun (bytes, count) key => match data.observe key with
    | .bytes value => (bytes + value.size, count + 1)
    | _ => (bytes, count)) (0, 0)

private def insertObject (data : CandidateData) (reference : ObjectRef) (bytes : Bytes) :
    Except ReadError CandidateData :=
  let key := objectAddress (objectKey reference)
  match data.objects.get? key with
  | some existing =>
    if existing = bytes then .ok data else .error (.corrupt .graph)
  | none => .ok { data with objects := data.objects.insert key bytes }

def CandidateData.putBlob (data : CandidateData) (hash : Hash) (bytes : Bytes) :
    Except ReadError (CandidateData × BlobRef) := do
  let reference : BlobRef := ⟨hash bytes, bytes.size⟩
  if ¬ reference.Valid then throw (.corrupt .reference)
  let data ← insertObject data (.blob reference) bytes
  return (data, reference)

/-- `decodeRecord` on the text of a record this program has just built: an admissible payload in a
valid envelope comes back as it is, so nobody parses it (`FvapiProof.Store.BuiltRecord`). -/
def decodeBuilt (kind : Kind) (payload : Fvapi.Json.Value) (bytes : Bytes) :
    Except ReadError Fvapi.Json.Value :=
  let envelope := makeEnvelope kind payload
  if Fvapi.Json.valid envelope = true ∧ Denotes (envelopeSchema .object) envelope ∧
      PayloadAdmissible kind payload then .ok payload
  else decodeRecord kind bytes

def CandidateData.putRecord (data : CandidateData) (hash : Hash) (kind : Kind)
    (payload : Fvapi.Json.Value) : Except ReadError (CandidateData × AnyRecordRef) := do
  let bytes := encodeRecord kind payload
  let reference : AnyRecordRef := ⟨kind, hash bytes, bytes.size⟩
  if ¬ reference.Valid then throw (.corrupt .reference)
  let _ ← decodeBuilt kind payload bytes
  let data ← insertObject data (.record reference) bytes
  return (data, reference)

/-- `putRecord` of a record whose text + reference its builder has made: `reference` = the text's
digest + size, the payload admissible (`FvapiProof.Store.RenewWrite`), so nothing prints, hashes or
decodes it again. -/
def CandidateData.putText (data : CandidateData) (reference : AnyRecordRef) (bytes : Bytes) :
    Except ReadError CandidateData :=
  if ¬ reference.Valid then .error (.corrupt .reference)
  else insertObject data (.record reference) bytes

def CandidateData.bind (data : CandidateData) (logical : LogicalRef) (reference : AnyRecordRef) :
    Except ReadError CandidateData :=
  let key := logicalAddress logical
  match data.logical.get? key with
  | some (existing, stored) =>
    if existing = logical ∧ stored = reference then .ok data else .error (.corrupt .graph)
  | none => .ok { data with logical := data.logical.insert key (logical, reference) }

end Fvapi.Store
