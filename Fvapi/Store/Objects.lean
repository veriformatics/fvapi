import Fvapi.Store.Codec

namespace Fvapi.Store

open Fvapi.Json

def jsonObject (fields : List (String × Value)) : Value := Value.object fields

def optionalValue {α : Type} (name : String) (f : α → Value) (x : Option α) :
    List (String × Value) := x.toList.map fun a => (name, f a)

def blobValue (r : BlobRef) : Value := jsonObject [
  ("sha256", .str r.digest.hex), ("bytes", .int r.bytes)]

def refValue (r : AnyRecordRef) : Value := jsonObject [
  ("kind", .str (kindName r.kind)), ("sha256", .str r.digest.hex), ("bytes", .int r.bytes)]

/-- Schema validation owns signedness/range; this projection never grants validity or access. -/
def objectRefOf (v : Value) : Option ObjectRef :=
  match member v "sha256", member v "bytes", member v "kind" with
  | some (.str h), some (.int n), none => some (.blob ⟨⟨h⟩, n.toNat⟩)
  | some (.str h), some (.int n), some (.str k) =>
      (kindOfName k).map fun kind => .record ⟨kind, ⟨h⟩, n.toNat⟩
  | _, _, _ => none

mutual
def references (v : Value) : List ObjectRef :=
  match objectRefOf v with
  | some ref => [ref]
  | none => match v with
    | .arr xs => referencesList xs
    | .obj fields => referencesMembers fields
    | _ => []
def referencesList : List Value → List ObjectRef
  | [] => [] | v :: vs => references v ++ referencesList vs
def referencesMembers : List (String × Value) → List ObjectRef
  | [] => [] | (_, v) :: rest => references v ++ referencesMembers rest
end

/-- Lineage is archival provenance; every other typed dependency remains operational. -/
def payloadEdges (kind : Kind) (p : Value) : List ObjectRef :=
  if kind = .generation then
    match p with
    | .obj ms => referencesMembers (ms.filter fun kv => kv.1 != "previous")
    | _ => []
  else references p

inductive Space where
  | blob | record
  deriving Repr, DecidableEq

structure ObjectKey where
  space : Space
  digest : Digest
  deriving Repr, DecidableEq

def objectKey : ObjectRef → ObjectKey
  | .blob r => ⟨.blob, r.digest⟩
  | .record r => ⟨.record, r.digest⟩

def valueEdges : ObjectValue → List ObjectRef
  | .blob _ => []
  | .record kind payload => payloadEdges kind payload

inductive Shade where
  | gray | black
  deriving Repr, DecidableEq

structure CacheEntry where
  key : ObjectKey
  bytes : Bytes
  shade : Shade
  deriving Repr, DecidableEq

abbrev ReadCache := List CacheEntry
abbrev ObjectObservations := ObjectKey → SourceRead

def cached (cache : ReadCache) (key : ObjectKey) : Option CacheEntry :=
  cache.find? (fun item => item.key == key)

def blacken (cache : ReadCache) (key : ObjectKey) : ReadCache :=
  cache.map fun item => if item.key = key then { item with shade := .black } else item

structure World where
  bytes : ObjectRef → Option Bytes
  records : AnyRecordRef → Option Value

def World.recordAt (w : World) (ref : Value) : Option Value :=
  match objectRefOf ref with | some (.record r) => w.records r | _ => none

def Stored (hash : Hash) (w : World) (ref : ObjectRef) : Prop := ref.Valid ∧
  ∃ bytes, w.bytes ref = some bytes ∧ bytes.length = ref.bytes ∧ hash bytes = ref.digest ∧
    match ref with
    | .blob _ => True
    | .record r => ∃ p, w.records r = some p ∧ decodeRecord r.kind bytes = .ok p

def Edge (w : World) (parent child : ObjectRef) : Prop :=
  ∃ r p, parent = .record r ∧ w.records r = some p ∧ child ∈ payloadEdges r.kind p

inductive Reachable (w : World) (roots : List ObjectRef) : ObjectRef → Prop
  | root {r : ObjectRef} : r ∈ roots → Reachable w roots r
  | child {parent child : ObjectRef} : Reachable w roots parent → Edge w parent child →
      Reachable w roots child

def ClosureValid (hash : Hash) (w : World) (roots : List ObjectRef) : Prop :=
  ∃ closure : List ObjectRef, closure.Nodup ∧
    (∀ ref, ref ∈ closure ↔ Reachable w roots ref) ∧
    (∀ ref ∈ closure, Stored hash w ref) ∧
    ∃ rank : ObjectRef → Nat, ∀ parent ∈ closure, ∀ child,
      Edge w parent child → rank child < rank parent

end Fvapi.Store
