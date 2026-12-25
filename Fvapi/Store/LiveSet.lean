import Fvapi.Store.Candidates
import Std.Data.TreeMap

/-! Store walks SW-K1 (`docs/contracts/U4A-storewalk.md`): the installed root's live closure as a
persistent map, so a seal visits only NEW objects. The frozen seal (`Seal.finish`) re-walked the
whole closure every batch; every edge occurrence re-ran `Valid` + `readObject` (hash + decode),
memo hits skipped only the hash + decode. Per live key: its validated reference, its decoded
references (a drop cascades without a decode) and `count` = edge occurrences from live objects +
the root mark. `backing` = the live objects' bytes (the candidate's own byte objects, shared) in
`CandidateData` shape: a pin reads through it with no copy (`CandidateData.over`). Persistent
(`TreeMap` path copying): an old root keeps its version without a whole-map copy. Exactness is
the external invariant `LiveExact` (proof library); this module carries no proof field. -/
namespace Fvapi.Store

structure LiveEntry where
  ref : ObjectRef
  edges : List ObjectRef
  count : Nat
  deriving Repr

/-- A NEW object a pruned walk read: key, validated reference, the source's byte object (the
candidate's own, shared) and decoded references. -/
structure LiveNew where
  key : ObjectKey
  ref : ObjectRef
  bytes : Bytes
  edges : List ObjectRef

/-- `CandidateData`'s object address (space, digest), compared the same way. -/
def liveAddress (key : ObjectKey) : Bool × String := (key.space == .record, key.digest.hex)

def liveCompare (first second : Bool × String) : Ordering :=
  if first.1 = second.1 then compare first.2 second.2
  else if first.1 then .gt else .lt

structure LiveSet where
  map : Std.TreeMap (Bool × String) LiveEntry liveCompare := {}
  backing : CandidateData := {}
  bytes : Nat := 0
  objects : Nat := 0
  /-- Σ `edges.length` over the entries: bounds a release cascade (`advance`'s fuel). -/
  edges : Nat := 0

namespace LiveSet

def find? (live : LiveSet) (key : ObjectKey) : Option LiveEntry := live.map.get? (liveAddress key)

def contains (live : LiveSet) (key : ObjectKey) : Bool := live.map.contains (liveAddress key)

/-- A NEW key's entry at count 0 (its parents' edges count it afterwards). -/
def add (live : LiveSet) (item : LiveNew) : LiveSet :=
  { map := live.map.insert (liveAddress item.key) ⟨item.ref, item.edges, 0⟩
    backing := live.backing.liveInsert item.key item.bytes
    bytes := live.bytes + item.bytes.length
    objects := live.objects + 1
    edges := live.edges + item.edges.length }

/-- One more edge occurrence (or the root mark) on a present key; absent = unchanged. -/
def bump (live : LiveSet) (key : ObjectKey) : LiveSet :=
  match live.find? key with
  | none => live
  | some entry =>
    let raised := { entry with count := entry.count + 1 }
    { live with map := live.map.insert (liveAddress key) raised }

/-- One edge occurrence (or the root mark) fewer; an entry reaching 0 leaves the set and its own
edges are released in turn. Each step consumes one worklist key; the worklist holds ≤ 1 + the
removed entries' edges ⇒ fuel `edges + objects + 1` never runs out on an exact set. A dropped
entry's byte count = its validated reference's length. -/
def release : Nat → LiveSet → List ObjectKey → LiveSet
  | 0, live, _ => live
  | _ + 1, live, [] => live
  | fuel + 1, live, key :: rest =>
    match live.find? key with
    | none => release fuel live rest
    | some entry =>
      if entry.count ≤ 1 then
        let dropped : LiveSet :=
          { map := live.map.erase (liveAddress key)
            backing := live.backing.liveErase key
            bytes := live.bytes - entry.ref.bytes
            objects := live.objects - 1
            edges := live.edges - entry.edges.length }
        release fuel dropped (entry.edges.map objectKey ++ rest)
      else
        let lowered := { entry with count := entry.count - 1 }
        release fuel { live with map := live.map.insert (liveAddress key) lowered } rest

end LiveSet

/-- `traverseFast` pruned at the live set: an edge into `live` is checked against its entry (the
entry's own reference ⇒ the earlier validation stands, no work; an alias ⇒ the frozen
`readObject` on the backing's bytes, its exact error) and never descended; NEW keys follow
`traverseFast` step for step. `found` = each NEW key read successfully, in first-read order; on a
successful walk = the frozen reads restricted to NEW keys (a failing key: frozen reads alone). -/
def traverseLive (hash : Hash) (observed : ObjectObservations) (live : LiveSet) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (found : List LiveNew) :
    Except ReadError FastCache × List LiveNew :=
  match tasks with
  | [] => (.ok cache, found.reverse)
  | .finish key :: rest => traverseLive hash observed live fuel (cache.blacken key) rest found
  | .enter reference :: rest =>
    if ¬ reference.Valid then (.error (.corrupt .reference), found.reverse)
    else
      let key := objectKey reference
      match live.find? key with
      | some entry =>
        if entry.ref = reference then traverseLive hash observed live fuel cache rest found
        else
          match readObject hash reference (live.backing.observe key) with
          | .error error => (.error error, found.reverse)
          | .ok _ => traverseLive hash observed live fuel cache rest found
      | none =>
        match cache.find? key with
        | some entry =>
          match readObject hash reference (.bytes entry.bytes) with
          | .error error => (.error error, found.reverse)
          | .ok _ =>
            if entry.shade = .gray then (.error (.corrupt .graph), found.reverse)
            else traverseLive hash observed live fuel cache rest found
        | none =>
          let source := observed key
          match readObject hash reference source with
          | .error error => (.error error, found.reverse)
          | .ok value =>
            match source with
            | .bytes bytes =>
              match fuel with
              | 0 => (.error (.corrupt .graph), found.reverse)
              | remaining + 1 =>
                let edges := valueEdges value
                traverseLive hash observed live remaining (cache.push key bytes)
                  (edges.map VisitTask.enter ++ .finish key :: rest)
                  (⟨key, reference, bytes, edges⟩ :: found)
            | _ => (.error (.corrupt .graph), found.reverse)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- The new root's live set from the old one: the pruned walk's NEW entries added at count 0,
then every NEW entry's edge occurrences + the new root mark counted, then the old root mark
released (cascading through entries that reach 0). -/
def LiveSet.advance (live : LiveSet) (found : List LiveNew)
    (newRoot oldRoot : Option ObjectKey) : LiveSet :=
  let added := found.foldl LiveSet.add live
  let counted := found.foldl (fun acc item =>
    item.edges.foldl (fun acc ref => acc.bump (objectKey ref)) acc) added
  let rooted := match newRoot with | some key => counted.bump key | none => counted
  match oldRoot with
  | some key => LiveSet.release (rooted.edges + rooted.objects + 1) rooted [key]
  | none => rooted

/-- A cached (visited) object over `bytes`: its reference + references re-derived from the bytes
(the visit validated them: a record's envelope names its kind, `decodeRecord` returns the
envelope's `payload`). -/
def liveNewOf (key : ObjectKey) (bytes : Bytes) : Option LiveNew :=
  match key.space with
  | .blob => some ⟨key, .blob ⟨key.digest, bytes.length⟩, bytes, []⟩
  | .record =>
    match Fvapi.Json.decode bytes.toByteArray with
    | .error _ => none
    | .ok envelope => (kindOfName (textAt envelope "kind")).map fun kind =>
        ⟨key, .record ⟨kind, key.digest, bytes.length⟩, bytes,
          payloadEdges kind (field envelope "payload")⟩

/-- Startup's live set from its closure visit (both startup routes): every cached object over
the installed candidate's own bytes (`data.observe`), counts = every edge occurrence + the root
mark. -/
def LiveSet.ofCache (cache : ReadCache) (data : CandidateData) (root : AnyRecordRef) : LiveSet :=
  let found := cache.filterMap fun item =>
    match data.observe item.key with
    | .bytes bytes => liveNewOf item.key bytes
    | _ => none
  LiveSet.advance {} found (some (objectKey (.record root))) none

end Fvapi.Store
