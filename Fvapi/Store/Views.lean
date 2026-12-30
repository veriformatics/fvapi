import Fvapi.Store.Commands
import Fvapi.Store.IndexKey
import Fvapi.Json.Size

/-! Independent authority membership, invariant state + declarative indexes/checkpoints. -/
namespace Fvapi.Store

open Fvapi.Json

def generationGroups (xs : List Nat) : List Nat :=
  xs.foldr (fun n rest => if rest.head? = some n then rest else n :: rest) []

/-- Startup replays U4 structure, not U5/U10/U12/U13's acceptance judgments. -/
def structuralPolicy : OwnerPolicy where
  lookup := fun _ _ => true
  check := fun _ _ => true
  workflow := fun _ _ _ => true
  admission := fun _ _ => true
  issuance := fun _ _ _ => true
  semanticFailure := fun _ _ => true
  provision := fun _ _ => true

inductive IndexKind where
  | entries | entryHeads | spec | digest | subject | rows | openMiss | idempotency
  deriving Repr, DecidableEq

inductive IndexItem where
  | entry (identity : EntryId)
  | entryHead (identity : EntryId)
  | spec (key : String) (identity : EntryId)
  | digest (key : String) (identity : EntryId)
  | subject (key : String) (identity : EntryId)
  | row (caller id : String) (revision : Nat)
  | openMiss (caller : String) (keys : Keys) (id : String) (revision : Nat)
  | idempotency (caller key row : String)
  deriving Repr, DecidableEq

def entryKey (e : EntryId) : List KeyAtom := [.text e.id, .number e.revision]

def indexKey : IndexItem → List KeyAtom
  | .entry e => entryKey e | .entryHead e => [.text e.id]
  | .spec key e | .digest key e | .subject key e => .text key :: entryKey e
  | .row caller id _ => [.text caller, .text id]
  | .openMiss caller keys _ _ => [.text caller, optionAtom keys.spec,
      optionAtom keys.artifact, optionAtom keys.statement]
  | .idempotency caller key _ => [.text caller, .text key]

def selectedRoots (s : State) (covered : Nat) : List LogicalRef :=
  (s.authority.keepPrefix covered).flatMap Event.roots

/-- The events' printed bytes, counted without printing. -/
def tailBytes (encodeEvent : Event → Value) (events : List Event) : Nat :=
  (events.map fun e => Fvapi.Json.printSize (encodeEvent e)).sum

def indexCandidates (state : State) : IndexKind → List IndexItem
  | .entries => state.entries.map (fun entry => .entry entry.identity)
  | .entryHeads => (state.entries.filter fun entry =>
      entry.identity.revision == latestEntryRevision state entry.identity.id).map
        (fun entry => .entryHead entry.identity)
  | .spec => state.entries.flatMap fun entry =>
      (arrayAt entry.payload "targets").map fun target =>
        .spec (textAt target "spec_id") entry.identity
  | .digest => state.entries.flatMap fun entry =>
      (arrayAt entry.payload "targets").map fun target =>
        .digest (textAt target "statement_digest") entry.identity
  | .subject => state.entries.filterMap fun entry =>
      ((member (field entry.payload "subject") "artifact_sha256").bind Value.asStr?).map
        (fun hash => .subject hash entry.identity)
  | .rows => (currentRows state).map fun row => .row row.caller row.id row.revision
  | .openMiss => (currentRows state).filterMap fun row =>
      if row.origin.kind = .miss ∧ (row.state = .queued ∨ row.state = .beingProved) then
        some (.openMiss row.caller row.origin.keys row.id row.revision)
      else none
  | .idempotency => state.origins.filterMap fun origin =>
      if origin.kind = .request then origin.idempotency.map fun key =>
        .idempotency origin.caller key origin.id
      else none

def index (state : State) (kind : IndexKind) : List IndexItem :=
  (indexCandidates state kind).eraseDups.mergeSort
    (fun a b => !decide (KeyLess (indexKey b) (indexKey a)))

end Fvapi.Store
