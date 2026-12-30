import Fvapi.Store.GraphValues
import FvapiProof.Json.Print.Builder

/-! `nodeText` = the canonical text of the node's envelope: each push appends its member's text. -/
namespace FvapiProof.Store.NodeText

open Fvapi.Store Fvapi.Json FvapiSpec.Json FvapiProof.Json Fvapi.Store.NodeText

/-- The value an edge's text spells. -/
def value (edge : NodeEdge) : Value :=
  edgeValue ⟨edge.first, edge.last, edge.count⟩ edge.blocks edge.object

theorem bytes_append (first second : ByteArray) :
    (first ++ second).data.toList = first.data.toList ++ second.data.toList := by
  simp [ByteArray.data_append]

theorem pushNat_int (out : ByteArray) (n : Nat) :
    (pushNat out n).data.toList = out.data.toList ++ canonical (.int n) := by
  have positive : ¬ ((n : Int) < 0) := by omega
  simp [pushNat_exact, canonical, intText, positive]

theorem named_exact (lead : UInt8) (name : String) :
    (named lead name).data.toList = lead :: strText name ++ [0x3A] := by
  simp [named, pushStr_exact]

theorem edge_sorted (range : Range) (blocks : Nat) (ref : AnyRecordRef) :
    edgeValue range blocks ref = .obj [("blocks", .int blocks), ("count", .int range.count),
      ("first", .int range.first), ("last", .int range.last),
      ("object", .obj [("bytes", .int ref.bytes), ("kind", .str (kindName ref.kind)),
        ("sha256", .str ref.digest.hex)])] := by
  simp [edgeValue, refValue, jsonObject, Value.object, Value.sortMembers, List.mergeSort]

theorem pushEdge_exact (out : ByteArray) (edge : NodeEdge) :
    (pushEdge out edge).data.toList = out.data.toList ++ canonical (value edge) := by
  rw [value, edge_sorted]
  simp only [pushEdge, bytes_push, bytes_append, pushNat_int, pushStr_exact, named_exact, canonical,
    canonicalMembers]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem pushEdges_exact (out : ByteArray) : (edges : List NodeEdge) →
    (pushEdges out edges).data.toList = out.data.toList ++ canonicalList (edges.map value)
  | [] => by simp [pushEdges, canonicalList]
  | [edge] => by simp [pushEdges, canonicalList, pushEdge_exact]
  | edge :: next :: rest => by
    rw [pushEdges, pushEdges_exact _ (next :: rest)]
    · simp only [bytes_push, pushEdge_exact, List.map_cons, canonicalList, List.append_assoc,
        List.cons_append, List.nil_append]
    · simp

/-- The payload whose text `nodeText` writes. -/
def payload (caller : String) (stream : Value) (level first last count blocks : Nat)
    (edges : List NodeEdge) : Value :=
  jsonObject [("caller_id", .str caller), ("stream", stream), ("level", .int level),
    ("first", .int first), ("last", .int last), ("count", .int count), ("blocks", .int blocks),
    ("children", .arr (edges.map value))]

theorem payload_sorted (caller : String) (stream : Value) (level first last count blocks : Nat)
    (edges : List NodeEdge) :
    payload caller stream level first last count blocks edges = .obj [("blocks", .int blocks),
      ("caller_id", .str caller), ("children", .arr (edges.map value)), ("count", .int count),
      ("first", .int first), ("last", .int last), ("level", .int level), ("stream", stream)] := by
  simp [payload, jsonObject, Value.object, Value.sortMembers, List.mergeSort]

theorem envelope_sorted (kind : Kind) (payload : Value) :
    makeEnvelope kind payload = .obj [("format", .str "fvapi.store.v1"),
      ("kind", .str (kindName kind)), ("payload", payload), ("requires", .arr []),
      ("version", .int 1)] := by
  simp [makeEnvelope, Value.object, Value.sortMembers, List.mergeSort]

theorem extract_all (bytes : ByteArray) : bytes.extract 0 bytes.size = bytes := by
  ext1
  simp

theorem nodeText_exact (caller : String) (stream : Value) (level first last count blocks : Nat)
    (edges : List NodeEdge) :
    nodeText caller stream level first last count blocks edges =
      encodeRecord .historyNode (payload caller stream level first last count blocks edges) := by
  unfold nodeText encodeRecord print
  dsimp only
  rw [extract_all]
  apply ByteArray.ext
  apply Array.ext'
  rw [printTo_exact, envelope_sorted, payload_sorted]
  simp only [head, tail, bytes_push, bytes_append, pushNat_int, pushStr_exact, printTo_exact,
    pushEdges_exact, named_exact, canonical, canonicalList, canonicalMembers,
    show (ByteArray.emptyWithCapacity (256 * edges.length + 512)).data.toList = [] from rfl,
    show ByteArray.empty.data.toList = [] from rfl]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

end FvapiProof.Store.NodeText
