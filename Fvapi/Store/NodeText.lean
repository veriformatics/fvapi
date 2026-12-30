import Fvapi.Store.Objects

/-! The text of a history node (P19 in its envelope), straight from its children: a node lists up to
128 of them and a commit writes the last path of three or four directories again, so one `Value`
per child cost more than the text itself. `nodeText` = `encodeRecord .historyNode` of the payload:
`FvapiProof.Store.NodeText`. -/
namespace Fvapi.Store

open Fvapi.Json

/-- One child of a history node: its items, its blocks, its object. -/
structure NodeEdge where
  first : Nat
  last : Nat
  count : Nat
  blocks : Nat
  object : AnyRecordRef

namespace NodeText

/-- A member's name + colon after `lead` = `{` (0x7B) | `,` (0x2C). -/
def named (lead : UInt8) (name : String) : Bytes :=
  (pushStr (ByteArray.empty.push lead) name).push 0x3A

def pushEdge (out : Bytes) (edge : NodeEdge) : Bytes :=
  let out := pushNat (out ++ named 0x7B "blocks") edge.blocks
  let out := pushNat (out ++ named 0x2C "count") edge.count
  let out := pushNat (out ++ named 0x2C "first") edge.first
  let out := pushNat (out ++ named 0x2C "last") edge.last
  let out := pushNat (out ++ (named 0x2C "object" ++ named 0x7B "bytes")) edge.object.bytes
  let out := pushStr (out ++ named 0x2C "kind") (kindName edge.object.kind)
  let out := pushStr (out ++ named 0x2C "sha256") edge.object.digest.hex
  (out.push 0x7D).push 0x7D

def pushEdges (out : Bytes) : List NodeEdge → Bytes
  | [] => out
  | [edge] => pushEdge out edge
  | edge :: rest => pushEdges ((pushEdge out edge).push 0x2C) rest

/-- The envelope up to the payload's first member (`blocks`). -/
def head : Bytes :=
  pushStr (named 0x7B "format") "fvapi.store.v1" ++
    pushStr (named 0x2C "kind") (kindName .historyNode) ++ named 0x2C "payload" ++
    named 0x7B "blocks"

/-- The envelope after the payload's last member. -/
def tail : Bytes :=
  ((ByteArray.empty.push 0x7D ++ named 0x2C "requires").push 0x5B).push 0x5D ++
    (pushNat (named 0x2C "version") 1).push 0x7D

end NodeText

open NodeText in
/-- `stream` = the stream's value. The text grows in a roomy buffer and is kept in one of its exact
size: a stored object keeps its buffer. -/
def nodeText (caller : String) (stream : Value) (level first last count blocks : Nat)
    (edges : List NodeEdge) : Bytes :=
  let out := pushNat (.emptyWithCapacity (256 * edges.length + 512) ++ head) blocks
  let out := pushStr (out ++ named 0x2C "caller_id") caller
  let out := (pushEdges ((out ++ named 0x2C "children").push 0x5B) edges).push 0x5D
  let out := pushNat (out ++ named 0x2C "count") count
  let out := pushNat (out ++ named 0x2C "first") first
  let out := pushNat (out ++ named 0x2C "last") last
  let out := pushNat (out ++ named 0x2C "level") level
  let out := printTo (out ++ named 0x2C "stream") stream ++ tail
  out.extract 0 out.size

end Fvapi.Store
