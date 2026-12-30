import Fvapi.Store.Candidates

/-! Store walks SW-K1 (`docs/contracts/U4A-storewalk.md`): the installed root's live closure as a
persistent map, so a seal visits only NEW objects. The frozen seal (`Seal.finish`) re-walked the
whole closure every batch; every edge occurrence re-ran `Valid` + `readObject` (hash + decode),
memo hits skipped only the hash + decode. Per live key: its validated reference, its decoded
references (a drop cascades without a decode) and `count` = edge occurrences from live objects +
the root mark. `backing` = the live objects' bytes (the candidate's own byte objects, shared) in
`CandidateData` shape: a pin reads through it with no copy (`CandidateData.over`). Persistent
(`ExtTreeMap` path copying): an old root keeps its version without a whole-map copy, and two sets
with the same lookups are equal, whatever order built them. Exactness is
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

structure LiveSet where
  map : Std.ExtTreeMap (Bool × String) LiveEntry addressCompare := {}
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
    bytes := live.bytes + item.bytes.size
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
          match cache.recheck hash reference entry.bytes with
          | .error error => (.error error, found.reverse)
          | .ok cache =>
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

/-! ### Renewals (cost close C2)

A commit writes the last path of each history directory again: up to 128 references a node, all
but the last the ones its old version holds. The full walk reads each such node back and looks up
every reference, `advance` counts them all up and `release` counts the old node's down again. A
renewal names the old version: the walk enters the references past the shared ones alone, and the
counting moves the shared ones over as they are. -/

/-- A NEW object. `old` = the live object whose place it takes; the references of both start alike:
`changed` = its own past the shared ones, `gone` = the old one's (none ⇒ all its own + none). -/
structure Renewal where
  item : LiveNew
  old : Option ObjectKey
  changed : List ObjectRef
  gone : List ObjectRef

/-- Both lists from their first difference on. -/
def pastShared : List ObjectRef → List ObjectRef → List ObjectRef × List ObjectRef
  | next :: nexts, old :: olds =>
    if next = old then pastShared nexts olds else (next :: nexts, old :: olds)
  | nexts, olds => (nexts, olds)

def LiveNew.whole (item : LiveNew) : Renewal := ⟨item, none, item.edges, []⟩

/-- `item` as the next version of the object at `old`, where that is live. -/
def LiveSet.renewal (live : LiveSet) (item : LiveNew) (old : Option ObjectKey) : Renewal :=
  match old with
  | none => item.whole
  | some old => match live.find? old with
    | none => item.whole
    | some entry =>
      let (changed, gone) := pastShared item.edges entry.edges
      ⟨item, some old, changed, gone⟩

/-- `traverseLive` where the writer hands over the nodes it has just made (`known`): a known node's
bytes + references come from there, and of its references only the changed ones are entered (each
shared one is its live entry's own ⇒ the full walk passes it without work). `share` = the identity:
what stays in the live set takes the texts of the objects' own keys (`CandidateData.shareRef`). -/
def traverseRenewed (hash : Hash) (observed : ObjectObservations) (share : ObjectRef → ObjectRef)
    (live : LiveSet) (known : List Renewal) (fuel : Nat) (cache : FastCache)
    (tasks : List VisitTask) (found : List Renewal) :
    Except ReadError FastCache × List Renewal :=
  match tasks with
  | [] => (.ok cache, found.reverse)
  | .finish key :: rest =>
    traverseRenewed hash observed share live known fuel (cache.blacken key) rest found
  | .enter reference :: rest =>
    if ¬ reference.Valid then (.error (.corrupt .reference), found.reverse)
    else
      let key := objectKey reference
      match live.find? key with
      | some entry =>
        if entry.ref = reference then
          traverseRenewed hash observed share live known fuel cache rest found
        else
          match readObject hash reference (live.backing.observe key) with
          | .error error => (.error error, found.reverse)
          | .ok _ => traverseRenewed hash observed share live known fuel cache rest found
      | none =>
        match cache.find? key with
        | some entry =>
          match cache.recheck hash reference entry.bytes with
          | .error error => (.error error, found.reverse)
          | .ok cache =>
            if entry.shade = .gray then (.error (.corrupt .graph), found.reverse)
            else traverseRenewed hash observed share live known fuel cache rest found
        | none =>
          match known.find? (fun renewal => renewal.item.ref == reference) with
          | some renewal =>
            match fuel with
            | 0 => (.error (.corrupt .graph), found.reverse)
            | remaining + 1 =>
              traverseRenewed hash observed share live known remaining
                (cache.push key renewal.item.bytes)
                (renewal.changed.map VisitTask.enter ++ .finish key :: rest) (renewal :: found)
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
                  let edges := (valueEdges value).map share
                  traverseRenewed hash observed share live known remaining (cache.push key bytes)
                    (edges.map VisitTask.enter ++ .finish key :: rest)
                    (LiveNew.whole ⟨key, reference, bytes, edges⟩ :: found)
              | _ => (.error (.corrupt .graph), found.reverse)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- `release`'s last step on a present key: the entry leaves, its references stay to be counted. -/
def LiveSet.drop (live : LiveSet) (key : ObjectKey) : LiveSet :=
  match live.find? key with
  | none => live
  | some entry =>
    { map := live.map.erase (liveAddress key)
      backing := live.backing.liveErase key
      bytes := live.bytes - entry.ref.bytes
      objects := live.objects - 1
      edges := live.edges - entry.edges.length }

/-- Whether the old root + the replaced objects (`olds`) leave together: each has one holder, that
holder leaves too (the old root, or a replaced object by a reference that its next version no longer
has), and nothing new refers to them. Then their shared references pass to the next versions. -/
def LiveSet.replaceable (live : LiveSet) (found : List Renewal) (newRoot oldRoot : ObjectKey)
    (olds gone : List ObjectKey) : Bool :=
  let leaving := oldRoot :: olds
  let single (key : ObjectKey) : Bool := (live.find? key).any fun entry => entry.count ≤ 1
  let held := ((live.find? oldRoot).map LiveEntry.edges).getD []
  decide leaving.Nodup && !leaving.contains newRoot && leaving.all single &&
    (olds.all fun old => gone.contains old || held.any fun ref => objectKey ref == old) &&
    found.all fun renewal => renewal.changed.all fun ref => !leaving.contains (objectKey ref)

/-- `advance` with the shared references passed over: the replaced objects leave, the NEW ones come
in, the changed references are counted, then the old root's mark + the replaced objects' other
references are released. Where the replaced objects stay in use: `advance`. -/
def LiveSet.advanceRenewed (live : LiveSet) (found : List Renewal) (newRoot oldRoot : ObjectKey) :
    LiveSet :=
  let olds := found.filterMap Renewal.old
  let gone := found.flatMap fun renewal => renewal.gone.map objectKey
  if live.replaceable found newRoot oldRoot olds gone then
    let added := found.foldl (fun acc renewal => acc.add renewal.item) (olds.foldl drop live)
    let counted := found.foldl (fun acc renewal =>
      renewal.changed.foldl (fun acc ref => acc.bump (objectKey ref)) acc) added
    let rooted := counted.bump newRoot
    release (rooted.edges + gone.length + 1) rooted (oldRoot :: gone)
  else live.advance (found.map Renewal.item) (some newRoot) (some oldRoot)

/-- A cached (visited) object over `bytes`: its reference + references re-derived from the bytes
(the visit validated them: a record's envelope names its kind, `decodeRecord` returns the
envelope's `payload`). -/
def liveNewOf (key : ObjectKey) (bytes : Bytes) : Option LiveNew :=
  match key.space with
  | .blob => some ⟨key, .blob ⟨key.digest, bytes.size⟩, bytes, []⟩
  | .record =>
    match Fvapi.Json.decode bytes with
    | .error _ => none
    | .ok envelope => (kindOfName (textAt envelope "kind")).map fun kind =>
        ⟨key, .record ⟨kind, key.digest, bytes.size⟩, bytes,
          payloadEdges kind (field envelope "payload")⟩

end Fvapi.Store
