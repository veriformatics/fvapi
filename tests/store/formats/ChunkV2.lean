import Fvapi.Store.Codec
import Fvapi.Store.Model
import Fvapi.Store.Views
import FvapiRef.Store.Views

/-! E-A56 (store walk SW-K2) codec + pure-adoption checks: P21 v2 chunk shape + strictly increasing
P22 keys (local `corrupt(payload)`), P19 checkpoint leaf self-check (local), P23 whole-checkpoint
occupancy at pure adoption. Every check runs; failures are listed, then the run fails. -/
namespace StoreChunkV2

open Fvapi.Json Fvapi.Store

private def hex64 (c : Char) : Value := .str ("".pushn c 64)

private def recRef (kind : String) : Value :=
  Value.object [("bytes", .int 100), ("kind", .str kind), ("sha256", hex64 'a')]

private def specItem (spec entry : String) : Value :=
  Value.object [("entry", Value.object [("id", .str entry), ("revision", .int 1)]),
    ("spec_id", .str spec)]

private def headItem (entry : String) (revision : Nat) : Value :=
  Value.object [("entry", Value.object [("id", .str entry), ("revision", .int revision)]),
    ("record", recRef "entry-revision")]

/-- v2 chunk (E-A56 P21): `{caller_id, index, items}`. -/
private def chunkV2 (index : String) (items : List Value) : Value :=
  Value.object [("caller_id", .str "founder"), ("index", .str index), ("items", .arr items)]

/-- v1 chunk (pre-erratum P21): also `source`, `first`, `last`; empty source authority. -/
private def chunkV1 (index : String) (items : List Value) : Value :=
  Value.object [("caller_id", .str "founder"), ("first", .int 1), ("index", .str index),
    ("items", .arr items), ("last", .int items.length),
    ("source", Value.object [("authority", Value.object [("blocks", .int 0), ("count", .int 0)]),
      ("operation", .int 0)])]

/-- A one-edge checkpoint-stream leaf node (P19) whose single descriptor declares `blocks`. -/
private def checkpointLeaf (blocks : Nat) : Value :=
  let edge := Value.object [("blocks", .int blocks), ("count", .int 1), ("first", .int 1),
    ("last", .int 1), ("object", recRef "index-chunk")]
  Value.object [("blocks", .int blocks), ("caller_id", .str "founder"),
    ("children", .arr [edge]), ("count", .int 1), ("first", .int 1), ("last", .int 1),
    ("level", .int 0),
    ("stream", Value.object [("index", .str "spec"), ("name", .str "checkpoint")])]

/-- E-A84: a node of `level` in `stream` over children of one record each: (kind, blocks). -/
private def nodeOver (stream : String) (level : Nat) (children : List (String × Nat)) : Value :=
  let edges := children.zipIdx.map fun ((kind, blocks), i) => Value.object [("blocks", .int blocks),
    ("count", .int 1), ("first", .int (i + 1)), ("last", .int (i + 1)), ("object", recRef kind)]
  Value.object [("blocks", .int (children.map Prod.snd).sum), ("caller_id", .str "founder"),
    ("children", .arr edges), ("count", .int children.length), ("first", .int 1),
    ("last", .int children.length), ("level", .int level),
    ("stream", Value.object (("name", .str stream) ::
      if stream = "checkpoint" then [("index", .str "spec")] else []))]

private def decodes (kind : Kind) (payload : Value) : Except ReadError Value :=
  decodeRecord kind (encodeRecord kind payload)

private def isPayloadError : Except ReadError Value → Bool
  | .error (.corrupt .payload) => true
  | _ => false

private def isOk : Except ReadError Value → Bool
  | .ok _ => true
  | _ => false

private def entry (id : String) : Entry := ⟨⟨id, 1⟩, Value.object []⟩

/-- `.entries` index over two entries introduced by one authority event. -/
private def twoEntries : State :=
  extend { store := "".pushn '0' 32, founder := "founder", generation := 0, counters := {} }
    "admit" "founder" [] [] [] [entry "ea", entry "eb"] [] [] [] []

private def adopt (chunks : List (List IndexItem)) : Except Error Checkpoint :=
  let state := twoEntries
  adoptCheckpoint (fun _ => Value.object []) state ⟨.entries, 0, [], [], []⟩
    ⟨.entries, 1, state.authority.take 1, chunks, state.authority.drop 1⟩ 100 1000000

private def adoptOk : Except Error Checkpoint → Bool
  | .ok _ => true
  | _ => false

private def adoptInvalid : Except Error Checkpoint → Bool
  | .error .invalid => true
  | _ => false

def checks : List (String × Bool) :=
  let item (id : String) : IndexItem := .entry ⟨id, 1⟩
  let node (stream : String) (level : Nat) (children : List (String × Nat)) :=
    decodes .historyNode (nodeOver stream level children)
  let leaf := ("segment", 1)
  let full := ("history-node", 128)
  let above := ("history-node", 1)
  [("p19-leaf-ok", isOk (node "authority" 0 [leaf, leaf, leaf])),
   ("p19-leaf-one-child-of-2-payload", isPayloadError (node "authority" 0 [("segment", 2)])),
   ("p19-leaf-last-child-of-2-payload",
      isPayloadError (node "answers" 0 [leaf, leaf, ("segment", 2)])),
   ("p19-leaf-over-chunk-payload", isPayloadError (node "authority" 0 [("index-chunk", 1)])),
   ("p19-leaf-over-node-payload", isPayloadError (node "requests" 0 [above])),
   ("p19-checkpoint-leaf-over-segment-payload", isPayloadError (node "checkpoint" 0 [leaf])),
   ("p19-branch-ok", isOk (node "authority" 1 [full, full, above])),
   ("p19-branch-of-one-ok", isOk (node "authority" 1 [above])),
   ("p19-checkpoint-branch-ok", isOk (node "checkpoint" 1 [full, above])),
   ("p19-branch-over-segment-payload", isPayloadError (node "authority" 1 [full, leaf])),
   ("p19-checkpoint-branch-over-chunk-payload",
      isPayloadError (node "checkpoint" 1 [("index-chunk", 1)])),
   ("p19-branch-short-child-payload", isPayloadError (node "authority" 1 [above, above])),
   ("p19-branch-long-child-payload",
      isPayloadError (node "authority" 1 [("history-node", 129), above])),
   ("p19-branch-over-capacity-payload",
      isPayloadError (node "authority" 1 [("history-node", 16385)])),
   ("p19-branch-at-capacity-ok", isOk (node "authority" 1 [("history-node", 16384)])),
   ("p21-v1-descending-keys-payload",
      isPayloadError (decodes .indexChunk (chunkV1 "spec" [specItem "beta" "ea",
        specItem "alpha" "eb"]))),
   ("p21-v1-equal-keys-payload",
      isPayloadError (decodes .indexChunk (chunkV1 "entry-heads" [headItem "ea" 1,
        headItem "ea" 2]))),
   ("p21-v2-ascending-ok",
      isOk (decodes .indexChunk (chunkV2 "spec" [specItem "alpha" "ea", specItem "beta" "eb"]))),
   ("p21-v2-descending-payload",
      isPayloadError (decodes .indexChunk (chunkV2 "spec" [specItem "beta" "ea",
        specItem "alpha" "eb"]))),
   ("p21-v1-fields-extra-payload",
      isPayloadError (decodes .indexChunk (chunkV1 "spec" [specItem "alpha" "ea",
        specItem "beta" "eb"]))),
   ("p19-checkpoint-leaf-blocks2-payload",
      isPayloadError (decodes .historyNode (checkpointLeaf 2))),
   ("p19-checkpoint-leaf-blocks1-ok", isOk (decodes .historyNode (checkpointLeaf 1))),
   ("p23-pure-two-short-chunks-invalid", adoptInvalid (adopt [[item "ea"], [item "eb"]])),
   ("p23-pure-one-chunk-ok", adoptOk (adopt [[item "ea", item "eb"]]))]

def run : IO Unit := do
  let failed := checks.filter fun check => !check.2
  for check in checks do
    IO.println s!"chunk-v2: {check.1} {if check.2 then "pass" else "FAIL"}"
  unless failed.isEmpty do
    throw (IO.userError s!"chunk-v2: {failed.length} of {checks.length} failed")

end StoreChunkV2
