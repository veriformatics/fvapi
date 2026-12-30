import FvapiProof.Store.AppendBranch
import FvapiProof.Store.BuiltRecord

open private Fvapi.Store.rangeEdge from Fvapi.Store.History
open private FvapiSpec.Store.req from FvapiSpec.Store.Payloads

/-! Cost close C2: a valid directory node's payload is admissible and its envelope is a value the
decoder returns, so its text reads back as the very payload: the writer of a node it has built has
nothing left to check. -/
namespace FvapiProof.Store.NodeAdmissible

open Fvapi.Store Fvapi.Json FvapiProof.Store.NodeText

theorem value_fields (edge : NodeEdge) :
    numberAt (value edge) "first" = edge.first ∧ numberAt (value edge) "last" = edge.last ∧
      numberAt (value edge) "count" = edge.count ∧ numberAt (value edge) "blocks" = edge.blocks ∧
      textAt (field (value edge) "object") "kind" = kindName edge.object.kind := by
  rw [value, edge_sorted]
  simp [numberAt, textAt, field, member]

/-- The kind of the objects under a node (E-A84). -/
def kindBelow (stream : Stream) (level : Nat) : Kind :=
  if level = 0 then match stream with | .checkpoint _ => .indexChunk | _ => .segment
  else .historyNode

/-- What a node's edges must say beside their schema. -/
structure EdgesFit (range : Range) (level blocks : Nat) (stream : Stream) (edges : List NodeEdge) :
    Prop where
  ranges : RangesExact range (edges.map fun edge => ⟨edge.first, edge.last, edge.count⟩)
  blocksSum : blocks = (edges.map NodeEdge.blocks).sum
  capacity : blocks ≤ 128 ^ (level + 1)
  kinds : ∀ edge ∈ edges, edge.object.kind = kindBelow stream level
  full : ∀ edge ∈ (if level = 0 then edges else edges.dropLast), edge.blocks = 128 ^ level

theorem adjacent_values : ∀ edges : List NodeEdge,
    AdjacentRanges (edges.map fun edge => ⟨edge.first, edge.last, edge.count⟩) →
    ChildrenAdjacent (edges.map value)
  | [], _ => trivial
  | [_], _ => trivial
  | first :: second :: rest, adjacent => by
    obtain ⟨joined, tail⟩ := adjacent
    refine ⟨?_, adjacent_values (second :: rest) tail⟩
    rw [(value_fields first).2.1, (value_fields second).1]
    exact joined

theorem child_kind (caller : String) (stream : Stream) (level first last count blocks : Nat)
    (edges : List NodeEdge) :
    childKind (payload caller (streamValue stream) level first last count blocks edges) =
      kindName (kindBelow stream level) := by
  have levelAt : numberAt (payload caller (streamValue stream) level first last count blocks edges)
      "level" = level := by
    rw [payload_sorted]
    simp [numberAt, member]
  unfold childKind kindBelow
  rw [levelAt, payload_sorted]
  split
  · cases stream <;>
      simp [streamValue, jsonObject, Value.object, Value.sortMembers, List.mergeSort, textAt,
        field, Fvapi.Store.member, kindName]
  · rfl

theorem payload_local {caller : String} {stream : Stream} {range : Range} {level blocks : Nat}
    {edges : List NodeEdge} (levelBound : level ≤ 7)
    (fit : EdgesFit range level blocks stream edges) :
    PayloadLocal .historyNode (payload caller (streamValue stream) level range.first range.last
      range.count blocks edges) := by
  obtain ⟨-, whole, each, first, last, counts, adjacent⟩ := fit.ranges
  have children : arrayAt (payload caller (streamValue stream) level range.first range.last
      range.count blocks edges) "children" = edges.map value := by
    rw [payload_sorted]
    simp [arrayAt, member]
  have number : ∀ name number, (name, number) ∈ [("level", level), ("first", range.first),
      ("last", range.last), ("count", range.count), ("blocks", blocks)] →
      numberAt (payload caller (streamValue stream) level range.first range.last range.count blocks
        edges) name = number := by
    intro name number inside
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at inside
    rw [payload_sorted]
    rcases inside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [numberAt, member]
  have levelAt := number "level" level (by simp)
  have firstAt := number "first" range.first (by simp)
  have lastAt := number "last" range.last (by simp)
  have countAt := number "count" range.count (by simp)
  have blocksAt := number "blocks" blocks (by simp)
  unfold PayloadLocal ChildrenLocal PackingLocal EdgesPacked
  simp only [children, levelAt, firstAt, lastAt, countAt, blocksAt, child_kind]
  refine ⟨levelBound, ?_, ?_, whole.2.2.2.2.2, ⟨?_, ?_, ?_, adjacent_values edges adjacent⟩,
    fit.capacity, ?_, ?_⟩
  · rw [← counts, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun edge _ => ((value_fields edge).2.2.1).symm
  · rw [fit.blocksSum, List.map_map]
    congr 1
    exact List.map_congr_left fun edge _ => ((value_fields edge).2.2.2.1).symm
  · intro child inside
    obtain ⟨edge, member, rfl⟩ := List.mem_map.mp inside
    rw [(value_fields edge).1, (value_fields edge).2.1, (value_fields edge).2.2.1]
    exact (each _ (List.mem_map.mpr ⟨edge, member, rfl⟩)).2.2.2.2.2
  · rw [← first, List.head?_map, List.head?_map, Option.map_map, Option.map_map]
    congr 1
    funext edge
    exact (value_fields edge).1
  · rw [← last, List.getLast?_map, List.getLast?_map, Option.map_map, Option.map_map]
    congr 1
    funext edge
    exact (value_fields edge).2.1
  · intro child inside
    obtain ⟨edge, member, rfl⟩ := List.mem_map.mp inside
    rw [(value_fields edge).2.2.2.2, fit.kinds edge member]
  · intro child inside
    have mapped : (if level = 0 then edges.map value else (edges.map value).dropLast) =
        (if level = 0 then edges else edges.dropLast).map value := by
      split
      · rfl
      · exact (List.map_dropLast ..).symm
    rw [mapped] at inside
    obtain ⟨edge, member, rfl⟩ := List.mem_map.mp inside
    rw [(value_fields edge).2.2.2.1, fit.full edge member]

theorem stream_json (stream : Stream) (valid : stream.Valid) :
    validIn 30 (streamValue stream) = true := by
  cases stream with
  | authority | requests | answers | changes =>
    simp [streamValue, jsonObject, Value.object, Value.sortMembers, validIn, validMembers,
      maxStringBytes]
    decide
  | attempts caller row =>
    obtain ⟨⟨⟨-, callerSize⟩, -⟩, rowSize, -⟩ := valid
    simp only [streamValue, jsonObject, Value.object, Value.sortMembers]
    simp [List.mergeSort, validIn, validMembers, maxStringBytes, rowSize]
    exact ⟨⟨by decide, decide_eq_true (by omega)⟩, ⟨by decide, by decide⟩, by decide⟩
  | evidence entry =>
    obtain ⟨⟨⟨-, idSize⟩, -⟩, -, revisionBound⟩ := valid
    simp only [streamValue, entryValue, jsonObject, Value.object, Value.sortMembers]
    simp [validIn, validMembers, maxStringBytes]
    exact ⟨⟨by decide, ⟨by decide, decide_eq_true (by omega)⟩, by decide,
      by simpa [maxInt, maxNumber] using revisionBound⟩, by decide, by decide⟩
  | checkpoint kind =>
    cases kind <;>
      simp [streamValue, indexName, jsonObject, Value.object, Value.sortMembers, validIn,
        validMembers, maxStringBytes] <;>
      decide

theorem edge_json {edge : NodeEdge} (range : Range.Valid ⟨edge.first, edge.last, edge.count⟩)
    (blocks : edge.blocks ≤ maxNumber) (object : edge.object.Valid) :
    validIn 29 (value edge) = true := by
  obtain ⟨-, firstLast, last, -, count, -⟩ := range
  obtain ⟨⟨hexSize, -⟩, -, bytes⟩ := object
  simp only at firstLast last count
  have kindSize : (kindName edge.object.kind).utf8ByteSize ≤ 65536 := by
    cases edge.object.kind <;> decide
  rw [value, edge_sorted]
  simp only [maxNumber] at blocks last count bytes
  simp [validIn, validMembers, maxStringBytes, maxInt, hexSize]
  repeat' apply And.intro
  all_goals first | decide | exact decide_eq_true (by omega)

theorem edges_json {depth : Nat} : ∀ {edges : List NodeEdge},
    (∀ edge ∈ edges, validIn depth (value edge) = true) → validList depth (edges.map value) = true
  | [], _ => by simp [validList]
  | edge :: rest, okay => by
    simp only [List.map_cons, validList, Bool.and_eq_true]
    exact ⟨okay edge (by simp), edges_json fun other inside => okay other (by simp [inside])⟩

theorem envelope_json {caller : String} {stream : Stream} {range : Range} {level blocks : Nat}
    {edges : List NodeEdge} (callerSize : caller.utf8ByteSize ≤ 65536) (streamValid : stream.Valid)
    (levelBound : level ≤ 7) (rangeValid : range.Valid) (blocksBound : blocks ≤ maxNumber)
    (edgesOk : ∀ edge ∈ edges, validIn 29 (value edge) = true) :
    Fvapi.Json.valid (makeEnvelope .historyNode (payload caller (streamValue stream) level
      range.first range.last range.count blocks edges)) = true := by
  obtain ⟨-, firstLast, last, -, count, -⟩ := rangeValid
  rw [envelope_sorted, payload_sorted]
  simp only [maxNumber] at blocksBound last count
  simp [valid, maxDepth, validIn, validMembers, validList, maxStringBytes, maxInt,
    stream_json stream streamValid, edges_json edgesOk]
  repeat' apply And.intro
  all_goals first | decide | exact decide_eq_true (by omega)

theorem envelope_split (schema : FvapiSpec.Store.Schema) (kind : Kind) (ms : List (String × Value))
    (full : FvapiSpec.Store.Denotes (FvapiSpec.Store.envelopeSchema schema)
      (makeEnvelope kind (.obj ms))) :
    FvapiSpec.Store.Denotes schema (.obj ms) ∧
      FvapiSpec.Store.Denotes (FvapiSpec.Store.envelopeSchema .object)
        (makeEnvelope kind (.obj ms)) := by
  rw [envelope_sorted] at full ⊢
  simp [FvapiSpec.Store.envelopeSchema, FvapiSpec.Store.Denotes, FvapiSpec.Store.FieldsDenote,
    FvapiSpec.Store.req, FvapiSpec.Store.required, FvapiSpec.Store.atom,
    FvapiSpec.Store.member] at full ⊢
  exact ⟨full.2.2.2, full.1, full.2.1, full.2.2.1⟩

/-- A node's text reads back as its payload. -/
theorem node_reads {caller : String} {stream : Stream} {range : Range} {level blocks : Nat}
    {edges : List NodeEdge}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) (streamValid : stream.Valid)
    (levelBound : level ≤ 7) (blocksPositive : 0 < blocks) (blocksBound : blocks ≤ maxNumber)
    (edgesBound : edges.length ≤ 128)
    (edgesValid : ∀ edge ∈ edges, 0 < edge.blocks ∧ edge.blocks ≤ maxNumber ∧ edge.object.Valid ∧
      edge.object.kind ∈ [.segment, .historyNode, .indexChunk])
    (fit : EdgesFit range level blocks stream edges) :
    decodeRecord .historyNode (encodeRecord .historyNode (payload caller (streamValue stream) level
        range.first range.last range.count blocks edges)) =
      .ok (payload caller (streamValue stream) level range.first range.last range.count blocks
        edges) := by
  obtain ⟨nonempty, rangeValid, each, -⟩ := fit.ranges
  have eachValid : ∀ edge ∈ edges, Range.Valid ⟨edge.first, edge.last, edge.count⟩ :=
    fun edge inside => each _ (List.mem_map.mpr ⟨edge, inside, rfl⟩)
  have positive : 0 < edges.length := by
    cases edges with
    | nil => simp at nonempty
    | cons _ _ => simp
  have full := History.historyEnvelopeSchema caller stream range level blocks (edges.map value)
    callerValid streamValid rangeValid levelBound blocksPositive blocksBound
    (by simpa using positive) (by simpa using edgesBound) (by
      intro child inside
      obtain ⟨edge, member, rfl⟩ := List.mem_map.mp inside
      obtain ⟨more, bound, object, kind⟩ := edgesValid edge member
      exact History.edgeSchemaDenotes _ edge.blocks edge.object (eachValid edge member) more bound
        object kind)
  change FvapiSpec.Store.Denotes _ (makeEnvelope .historyNode (payload caller (streamValue stream)
    level range.first range.last range.count blocks edges)) at full
  have sorted := payload_sorted caller (streamValue stream) level range.first range.last range.count
    blocks edges
  obtain ⟨denotes, enveloped⟩ := envelope_split _ _ _ (sorted ▸ full)
  rw [← sorted] at denotes enveloped
  have admissible : PayloadAdmissible .historyNode (payload caller (streamValue stream) level
      range.first range.last range.count blocks edges) := by
    refine ⟨(Formats.schema_exact _ _).mpr ?_, payload_local levelBound fit⟩
    rw [Formats.payload_schema]
    exact denotes
  have generic : Denotes (envelopeSchema .object) (makeEnvelope .historyNode (payload caller
      (streamValue stream) level range.first range.last range.count blocks edges)) := by
    refine (Formats.schema_exact _ _).mpr ?_
    rw [Formats.envelope_schema]
    exact enveloped
  have readable := envelope_json (caller := caller) (level := level) (blocks := blocks)
    (edges := edges) (by
      have := callerValid.1.2
      omega) streamValid levelBound rangeValid blocksBound fun edge inside => by
      obtain ⟨-, bound, object, -⟩ := edgesValid edge inside
      exact edge_json (eachValid edge inside) bound object
  rw [← BuiltRecord.decodeBuilt_eq]
  unfold decodeBuilt
  simp only [readable, generic, admissible, and_self, ↓reduceIte]

theorem sum_ones {α : Type} : ∀ values : List α, (values.map fun _ => 1).sum = values.length
  | [] => rfl
  | _ :: rest => by
    rw [List.map_cons, List.sum_cons, sum_ones rest, List.length_cons]
    omega

/-- The edges a directory node's payload lists. -/
def childEdges : Directory → List NodeEdge
  | .leaf _ _ _ blocks => blocks.map fun block => Fvapi.Store.rangeEdge block.range 1 block.ref
  | .branch _ _ _ _ _ children => children.map fun child =>
      Fvapi.Store.rangeEdge child.range child.blocks child.ref.erase

/-- The text of a valid directory node reads back as its payload. -/
theorem directory_reads {caller : String}
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller)) {directory : Directory}
    (valid : directory.Valid) (streamValid : directory.stream.Valid)
    (blocksBound : directory.blocks ≤ maxNumber) :
    decodeRecord .historyNode (encodeRecord .historyNode (payload caller
        (streamValue directory.stream) directory.level directory.range.first directory.range.last
        directory.range.count directory.blocks (childEdges directory))) =
      .ok (payload caller (streamValue directory.stream) directory.level directory.range.first
        directory.range.last directory.range.count directory.blocks (childEdges directory)) := by
  have positive := History.directoryBlocksPositive directory valid
  cases valid with
  | @leaf ref stream summary blocks refValid some cap ranges elements =>
    refine node_reads callerValid streamValid (Nat.zero_le _) positive blocksBound
      (by simpa [childEdges] using cap) ?_ ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro edge inside
      obtain ⟨block, member, rfl⟩ := List.mem_map.mp inside
      obtain ⟨-, refOk, kind⟩ := elements block member
      refine ⟨Nat.one_pos, (by decide : 1 ≤ maxNumber), refOk, ?_⟩
      show block.ref.kind ∈ _
      cases stream <;> simp_all
    · show RangesExact summary ((blocks.map _).map _)
      rw [List.map_map]
      exact ranges
    · show blocks.length = ((blocks.map _).map NodeEdge.blocks).sum
      rw [List.map_map]
      exact (sum_ones blocks).symm
    · exact cap
    · intro edge inside
      obtain ⟨block, member, rfl⟩ := List.mem_map.mp inside
      obtain ⟨-, -, kind⟩ := elements block member
      show block.ref.kind = kindBelow stream 0
      cases stream <;> exact kind
    · intro edge inside
      obtain ⟨block, -, rfl⟩ := List.mem_map.mp inside
      rfl
  | @branch ref stream summary level blocks children refValid levelPositive levelBound some cap
      childValid childShape ranges counted packed capacity =>
    have bounded : (children.map Directory.blocks).sum ≤ maxNumber := by
      rw [← counted]
      exact blocksBound
    refine node_reads callerValid streamValid levelBound positive blocksBound
      (by simpa [childEdges] using cap) ?_ ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro edge inside
      obtain ⟨child, member, rfl⟩ := List.mem_map.mp inside
      exact ⟨History.directoryBlocksPositive child (childValid child member),
        History.directorySumBound children child member bounded,
        History.directoryReferenceValid child (childValid child member), by
          show Kind.historyNode ∈ _
          simp⟩
    · show RangesExact summary ((children.map _).map _)
      rw [List.map_map]
      exact ranges
    · show blocks = ((children.map _).map NodeEdge.blocks).sum
      rw [List.map_map]
      exact counted
    · exact capacity
    · intro edge inside
      obtain ⟨child, -, rfl⟩ := List.mem_map.mp inside
      show Kind.historyNode = kindBelow stream level
      unfold kindBelow
      rw [ite_eq_right (Nat.ne_of_gt levelPositive)]
    · intro edge inside
      simp only [Directory.level, Nat.ne_of_gt levelPositive, ↓reduceIte, childEdges,
        ← List.map_dropLast] at inside ⊢
      obtain ⟨child, member, rfl⟩ := List.mem_map.mp inside
      show child.blocks = 128 ^ level
      rw [packed child member, ← (childShape child (List.dropLast_subset _ member)).2]
      rfl

end FvapiProof.Store.NodeAdmissible
