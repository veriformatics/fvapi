import Fvapi.Store.Read
import FvapiRef.Store.CollectionTypes

/-! Reference of the read side: a collection as the list of all its values, which the reviewed reads
(`Collections.lean`) + their proofs speak about. The shipped pages build the values that they return
(`Members.lean`, `Read.lean`), the same ones on every installed root
(`FvapiProof.Store.Members`); no program imports this module. -/
namespace Fvapi.Store

open Fvapi.Json

private def rowSnapshot (root : SealedRoot) (row : Row) (hash : Hash) :
    Except RuntimeError Value := logicalSnapshot root (.row row.caller row.id row.revision) hash

private def matchCollection (root : SealedRoot) (data : CandidateData) (caller collection : String)
    (filter : Value) (owner : Option BlobRef) (hash : Hash) :
    Except RuntimeError (List Value) := do
  if collection = "other_matches" ∧ (entryAt root.state (entryId (field filter "hit"))).isNone then
    throw (.semantic .missingEntry)
  let members ← storedMatches data caller collection filter owner hash
  let keys := field filter "keys"
  for identity in members do
    let some entry := entryAt root.state identity | throw (.semantic .invalid)
    if collection = "other_matches" then
      if identity = entryId (field filter "hit") ∨
          ¬ keyMatches ⟨(member keys "spec_id").bind Value.asStr?,
            (member keys "artifact_sha256").bind Value.asStr?,
            (member keys "statement_digest").bind Value.asStr?⟩ entry then
        throw (.semantic .invalid)
    else
      let key := textAt filter "key_name"
      let selected := Value.object [(key, field keys key)]
      if ¬ keyMatches ⟨(member selected "spec_id").bind Value.asStr?,
          (member selected "artifact_sha256").bind Value.asStr?,
          (member selected "statement_digest").bind Value.asStr?⟩ entry then
        throw (.semantic .invalid)
  return members.map entryValue

private def selectedRows (state : State) (caller : String) (filter : Value) : List Row :=
  (currentRows state).filter fun row => row.caller == caller &&
    optionalEqual filter "state" (.str (rowStateName row.state))

def structuralCollectionSelector : CollectionSelector where
  rows := fun state caller filter =>
    (selectedRows state caller filter).mergeSort (fun first second => first.id ≤ second.id)
  catalog := fun state _ => (index state .entryHeads).filterMap fun item => match item with
    | .entryHead identity => some identity | _ => none
  otherMatches := fun _ _ _ _ => []
  keyMatches := fun _ _ _ _ => []

private def knownMembers (state : State) (members : List EntryId) : Bool :=
  decide members.Nodup && members.all (fun identity => (entryAt state identity).isSome)

/-- Every callable surface shares these store guards; only owner ordering/membership is supplied. -/
def readCollectionWithSelector (root : SealedRoot) (caller collection : String) (filter : Value)
    (select : CollectionSelector) (hash : Hash) : Except RuntimeError (List Value) := do
  if ¬ ScalarDenotes .token (.str caller) ∨ ¬ collectionFilterValid collection filter ∨
      ¬ JsonValid filter then throw (.semantic .invalid)
  if let some error := collectionMissingTarget root.state caller collection filter then
    throw (pinError error)
  if let some kind := internalKind collection then
    let items := (index root.state kind).filter (matchesIndex caller filter)
    return items.map (indexItemValue root.data.address)
  return ← match collection with
  | "requests" =>
    (root.state.audits.filter fun audit => audit.context.actor.caller == caller).mapM
      (fun audit => logicalSnapshot root (.audit audit.ordinal) hash)
  | "catalog" =>
    let members := select.catalog root.state caller
    if ¬ knownMembers root.state members then throw (.semantic .invalid)
    members.mapM fun identity => logicalSnapshot root (.entry identity) hash
  | "rows" =>
    let rows := select.rows root.state caller filter
    let expected := selectedRows root.state caller filter
    if ¬ rows.Nodup ∨ ¬ rows.all (fun row => row ∈ expected) ∨
        ¬ expected.all (fun row => row ∈ rows) then throw (.semantic .invalid)
    rows.mapM fun row => rowSnapshot root row hash
  | "answers" =>
    (root.state.answers.filter fun answer => answer.caller == caller).mapM
      (fun answer => logicalSnapshot root (.answer answer.caller answer.id) hash)
  | "changes" =>
    (root.state.revisions.filter fun row => row.caller == caller &&
      numberAt filter "since" < row.seq).mapM fun row => rowSnapshot root row hash
  | "attempts" =>
    let some row := root.state.revisions.find? (fun row => row.caller == caller &&
      row.id == textAt filter "row" && row.revision == numberAt filter "revision") |
      throw (.semantic .missingRow)
    let snapshot ← rowSnapshot root row hash
    let some records := historyItems? root.state root.data.world
      (field (field snapshot "payload") "attempts") (.attempts caller row.id) |
      throw (.object (.corrupt .graph))
    let latest := (row.attempts.filter fun attempt =>
      latestAttempt row.attempts attempt.number == some attempt).mergeSort
        (fun a b => b.number ≤ a.number)
    latest.mapM fun attempt => do
      let some reference := records.find? (fun reference =>
        match objectRefOf reference with
        | some (.record reference) => match root.data.world.records reference with
          | some payload => numberAt payload "event" == attempt.event
          | _ => false
        | _ => false) | throw (.object (.corrupt .graph))
      let some (.record reference) := objectRefOf reference |
        throw (.object (.corrupt .graph))
      recordSnapshot root.data reference hash
  | "other_matches" | "key_matches" =>
    let keys : Keys := ⟨(member (field filter "keys") "spec_id").bind Value.asStr?,
      (member (field filter "keys") "artifact_sha256").bind Value.asStr?,
      (member (field filter "keys") "statement_digest").bind Value.asStr?⟩
    let members := if collection = "other_matches" then
        select.otherMatches root.state caller keys (entryId (field filter "hit"))
      else select.keyMatches root.state caller keys (textAt filter "key_name")
    if ¬ knownMembers root.state members then throw (.semantic .invalid)
    return members.map entryValue
  | _ => throw (.semantic .invalid)

def descriptorCollectionSelector (source : State) (caller collection : String) (filter : Value)
    (members : List EntryId) : CollectionSelector := {
  structuralCollectionSelector with
  otherMatches := fun state owner keys hit =>
    if state = source ∧ owner = caller ∧ collection = "other_matches" ∧
        keysValue keys = field filter "keys" ∧ entryValue hit = field filter "hit" then members
    else []
  keyMatches := fun state owner keys name =>
    if state = source ∧ owner = caller ∧ collection = "key_matches" ∧
        keysValue keys = field filter "keys" ∧ name = textAt filter "key_name" then members
    else [] }

def readCollection (root : SealedRoot) (data : CandidateData) (caller collection : String)
    (filter : Value) (owner : Option BlobRef) (hash : Hash) :
    Except RuntimeError (List Value) := do
  if ¬ ScalarDenotes .token (.str caller) ∨ ¬ collectionFilterValid collection filter ∨
      ¬ JsonValid filter then throw (.semantic .invalid)
  let select ← if collection ∈ ["other_matches", "key_matches"] then do
      let values ← matchCollection root data caller collection filter owner hash
      pure (descriptorCollectionSelector root.state caller collection filter (values.map entryId))
    else pure structuralCollectionSelector
  readCollectionWithSelector root caller collection filter select hash

end Fvapi.Store
