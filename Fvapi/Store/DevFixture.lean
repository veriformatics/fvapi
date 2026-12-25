import Fvapi.Store.Fixture
import Fvapi.Store.DevProtocol
import Fvapi.Store.Seal
import Std.Data.HashSet

namespace Fvapi.Store.DevFixture

open Fvapi.Json

private def nodeSchema : Schema := .union [
  .record [required "path" (atom (.text 1 4096)), required "kind" (literal "regular"),
    required "data" (atom .id128)],
  .record [required "path" (atom (.text 1 4096)), required "kind" (literal "directory")],
  .record [required "path" (atom (.text 1 4096)), required "kind" (literal "symlink"),
    required "target" (atom (.text 1 4096))]]

private def acknowledgmentSchema : Schema := .record [required "ticket" (atom .id128),
  required "generation" (atom .number)]

def schema : Schema := .record [required "op" (literal "import"),
  required "nodes" (.array 0 maxNumber nodeSchema),
  required "acknowledgments" (.array 0 maxNumber acknowledgmentSchema),
  required "blobs" (.array 0 1024 .object)]

def decode (header : Value) (attachments : List DevProtocol.Attachment) :
    Except Unit (Persistence × List Acknowledgment) := do
  if ¬ Denotes schema header then throw ()
  let nodes ← (arrayAt header "nodes").mapM fun value => do
    let path := textAt value "path"
    if ¬ fixturePath path then throw ()
    match textAt value "kind" with
    | "directory" => pure (FixtureNode.mk path .directory [])
    | "symlink" => pure (FixtureNode.mk path .symlink
        (textAt value "target").toUTF8.data.toList)
    | _ =>
      let some attachment := attachments.find? (fun item => item.id == textAt value "data") |
        throw ()
      pure (FixtureNode.mk path .regular attachment.data.data.toList)
  let used := (arrayAt header "nodes").filterMap fun node =>
    (member node "data").bind Value.asStr?
  if ¬ attachments.all (fun attachment => attachment.id ∈ used) then throw ()
  let persistence ← fixturePersistence nodes
  let acknowledgments := (arrayAt header "acknowledgments").map fun value =>
    Acknowledgment.mk (textAt value "ticket") (numberAt value "generation")
  return (persistence, acknowledgments)

private def id (number : Nat) : String :=
  let bytes := (List.range 16).map fun index => UInt8.ofNat (number / 256 ^ (15 - index) % 256)
  Fvapi.Hash.hex bytes.toByteArray

private def acknowledgmentValue (ack : Acknowledgment) : Value := .object [
  ("ticket", .str ack.ticket), ("generation", .int ack.generation)]

/-- Attachment identities are response-local and deterministic; no purpose entropy is spent.
Arrays + the running size: list appends + `attachments.length` per node were O(n²). -/
def encode (nodes : List FixtureNode) (acknowledgments : Hist Acknowledgment) :
    Value × List DevProtocol.Attachment := Id.run do
  let mut attachments : Array DevProtocol.Attachment := #[]
  let mut values : Array Value := #[]
  for node in nodes do
    let base := [("path", .str node.path)]
    match node.kind with
    | .directory => values := values.push (.object (base ++ [("kind", .str "directory")]))
    | .symlink =>
      let target := String.fromUTF8! node.bytes.toByteArray
      values := values.push (.object (base ++ [("kind", .str "symlink"), ("target", .str target)]))
    | .regular =>
      let key := id (attachments.size + 1)
      attachments := attachments.push ⟨key, node.bytes.toByteArray⟩
      values := values.push (.object (base ++ [("kind", .str "regular"), ("data", .str key)]))
  return (.object [("nodes", .arr values.toList),
    ("acknowledgments", .arr (acknowledgments.map acknowledgmentValue))], attachments.toList)

/-- Pure export reflects exact selected bytes, not a separately generated expected store. -/
def rootNodes (root : SealedRoot) (data : CandidateData) (includeUnselected : Bool) :
    List FixtureNode :=
  -- Live-set membership (store walks SW-K1): one map lookup per cached object.
  let cache := if includeUnselected then data.cache else
    root.data.cache.filter fun item => root.live.contains item.key
  -- First occurrences in cache order (`eraseDups` order).
  let shardPaths := (cache.foldl (fun (seen, paths) item =>
      let path := String.intercalate "/" (((objectPath item.key).splitOn "/").take 2)
      if seen.contains path then (seen, paths) else (seen.insert path, path :: paths))
    (({} : Std.HashSet String), ([] : List String))).2.reverse
  [⟨"LOCK", .regular, []⟩, ⟨"records", .directory, []⟩, ⟨"blobs", .directory, []⟩,
    ⟨"tmp", .directory, []⟩, ⟨"CURRENT", .regular, root.current⟩] ++
    (shardPaths.map fun path => ⟨path, .directory, []⟩) ++
    cache.map (fun item => ⟨objectPath item.key, .regular, item.bytes⟩)

/-- `image` nodes whose path a `selected` node has (path set: per-node list scans were O(n²)). -/
def selectedNodes (image selected : List FixtureNode) : List FixtureNode :=
  let paths : Std.HashSet String := Std.HashSet.ofList (selected.map (·.path))
  image.filter fun node => paths.contains node.path

end Fvapi.Store.DevFixture
