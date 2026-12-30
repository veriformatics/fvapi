import Fvapi.Store.Seal
import FvapiRef.Store.Graph

namespace Fvapi.Store

open Fvapi.Json

inductive Collection where
  | entries | entryHeads | spec | digest | subject | rowsIndex | rows | openMiss | idempotency
  | requests | answers | changes | attempts | catalog | otherMatches | keyMatches
  deriving Repr, DecidableEq

def Collection.name : Collection → String
  | .entries => "entries" | .entryHeads => "entry-heads" | .spec => "spec"
  | .digest => "digest" | .subject => "subject" | .rowsIndex => "rows_index" | .rows => "rows"
  | .openMiss => "open-miss" | .idempotency => "idempotency" | .requests => "requests"
  | .answers => "answers" | .changes => "changes" | .attempts => "attempts"
  | .catalog => "catalog" | .otherMatches => "other_matches" | .keyMatches => "key_matches"

structure Query where
  collection : Collection
  caller : String
  filters : Value
  deriving Repr

structure CollectionSelector where
  rows : State → String → Value → List Row
  catalog : State → String → List EntryId
  otherMatches : State → String → Keys → EntryId → List EntryId
  keyMatches : State → String → Keys → String → List EntryId

/-- Only a finite key-indexed byte view can back a snapshot; the proof carries no runtime arena. -/
def WorldBound (world : World) : Prop := ∃ cache : ReadCache, world = cacheWorld cache

structure SnapshotData where
  instanceId : String
  root : RecordRef .generation
  state : State
  address : AddressMap
  world : World
  worldBinding : WorldBound world

structure PinnedCollection where
  context : CursorContext
  query : Query
  data : Option SnapshotData
  items : List Value
  retainedBytes : Nat
  pinnedBytes : Nat

structure EmittedPage where
  page : Page
  next : Option String
  table : List Cursor
  remaining : List Entropy

end Fvapi.Store
