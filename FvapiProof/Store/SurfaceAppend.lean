import FvapiProof.Store.SurfaceStreams
import FvapiProof.Store.Formats.Bounds
import FvapiProof.Store.NodeText
import FvapiProof.Hash
import FvapiProof.Store.SurfacePrivate

open private Fvapi.Store.nodeRef Fvapi.Store.rangeText Fvapi.Store.rangeEdge Fvapi.Store.leaf
  Fvapi.Store.branch Fvapi.Store.summary Fvapi.Store.appendNode Fvapi.Store.appendBlock
  from Fvapi.Store.History

open private FvapiSpec.Store.req from FvapiSpec.Store.Payloads

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats FvapiProof.Store.Formats Fvapi.Json

variable {hash : Fvapi.Store.Hash}

set_option maxRecDepth 4096 in
private theorem hexByteFactsFin : ∀ index : Fin 256,
    let bytes := [UInt8.ofNat index.val]
    ((FvapiSpec.Hash.hexChars bytes).flatMap String.utf8EncodeChar).length = 2 ∧
      (FvapiSpec.Hash.hexChars bytes).all Fvapi.Store.lowerHex = true := by
  decide

private theorem hexByteFacts (byte : UInt8) :
    ((FvapiSpec.Hash.hexChars [byte]).flatMap String.utf8EncodeChar).length = 2 ∧
      (FvapiSpec.Hash.hexChars [byte]).all Fvapi.Store.lowerHex = true := by
  simpa using hexByteFactsFin ⟨byte.toNat, byte.toNat_lt⟩

private theorem hexListFacts (bytes : List UInt8) :
    ((FvapiSpec.Hash.hexChars bytes).flatMap String.utf8EncodeChar).length = 2 * bytes.length ∧
      (FvapiSpec.Hash.hexChars bytes).all Fvapi.Store.lowerHex = true := by
  induction bytes with
  | nil => simp [FvapiSpec.Hash.hexChars]
  | cons byte rest ih =>
    have head := hexByteFacts byte
    simp only [FvapiSpec.Hash.hexChars, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
      List.length_append, List.length_nil, List.all_append, List.all_nil, Bool.and_eq_true,
      List.length_cons, Nat.add_zero, and_true] at head ih ⊢
    exact ⟨by omega, head.2, ih.2⟩

/-- Two digits a byte. -/
theorem hexShape (bytes : Fvapi.Store.Bytes) :
    Fvapi.Store.Hex (2 * bytes.size) (Fvapi.Hash.hex bytes) := by
  have chars := FvapiProof.Hash.hex_exact bytes
  have facts := hexListFacts bytes.data.toList
  have encoded := congrArg ByteArray.size (String.utf8Encode_toList (b := Fvapi.Hash.hex bytes))
  have length : ((Fvapi.Hash.hex bytes).toList.flatMap String.utf8EncodeChar).length =
      (Fvapi.Hash.hex bytes).utf8ByteSize := by simpa [List.utf8Encode] using encoded
  rw [chars, facts.1] at length
  refine ⟨?_, ?_⟩
  · rw [← length]
    rfl
  · rw [chars]
    exact facts.2

theorem sha256Shape (shape : Sha256Output32) : HashShape Fvapi.Store.sha256 := by
  intro bytes bounded
  change Fvapi.Store.Hex 64 (Fvapi.Store.sha256 bytes).hex
  have size : (Fvapi.Hash.sha256 bytes).size = 32 := shape bytes bounded
  have hex := hexShape (Fvapi.Hash.sha256 bytes)
  rw [size] at hex
  exact hex

theorem serializedHistoryBound (payload : Value)
    (schema : FvapiSpec.Store.Denotes
      (FvapiSpec.Store.envelopeSchema (FvapiSpec.Store.payloadSchema .historyNode))
      (Fvapi.Store.makeEnvelope .historyNode payload)) :
    (Fvapi.Store.encodeRecord .historyNode payload).size ≤ Fvapi.Store.maxNumber := by
  have allowed : generationSchema
      (FvapiSpec.Store.envelopeSchema (FvapiSpec.Store.payloadSchema .historyNode)) = true := by
    decide
  have bound := schema_length_bound _ _ allowed schema
  have cap : FvapiSpec.Store.recordBound .historyNode ≤ Fvapi.Store.maxNumber := by decide
  rw [Fvapi.Store.encodeRecord, FvapiProof.Bytes.size_toList, FvapiProof.Json.print_exact]
  exact Nat.le_trans bound cap

theorem serializedHistoryPositive (payload : Value) :
    0 < (Fvapi.Store.encodeRecord .historyNode payload).size := by
  rw [Fvapi.Store.encodeRecord, FvapiProof.Bytes.size_toList, FvapiProof.Json.print_exact]
  simp [Fvapi.Store.makeEnvelope, Value.object, FvapiSpec.Json.canonical]

theorem nativeStreamValue (stream : Fvapi.Store.Stream) :
    Fvapi.Store.streamValue stream =
      FvapiSpec.Store.streamValue (FvapiSpec.StoreModel.toStream stream) := by
  cases stream <;> try rfl
  case checkpoint kind => cases kind <;> rfl

theorem streamSchemaDenotes (stream : FvapiSpec.Store.Stream) (valid : stream.Valid) :
    FvapiSpec.Store.Denotes FvapiSpec.Store.streamSchema (FvapiSpec.Store.streamValue stream) := by
  cases stream <;>
    simp [FvapiSpec.Store.streamSchema, FvapiSpec.Store.streamValue, FvapiSpec.Store.Stream.Valid,
      FvapiSpec.Store.entrySchema, FvapiSpec.Store.entryValue, FvapiSpec.Store.entryIdValid,
      FvapiSpec.Store.req, FvapiSpec.Store.required, FvapiSpec.Store.atom,
      FvapiSpec.Store.enumeration, FvapiSpec.Store.literal, FvapiSpec.Store.Denotes,
      FvapiSpec.Store.FieldsDenote, FvapiSpec.Store.BranchDenotes, FvapiSpec.Store.ScalarDenotes,
      FvapiSpec.Store.Between, FvapiSpec.Store.jsonObject, List.mergeSort,
      FvapiSpec.Store.member] at valid ⊢
  all_goals try exact valid
  case evidence entry => exact ⟨valid.1, by omega, valid.2.2⟩
  case checkpoint kind =>
    cases kind <;> simp [FvapiSpec.Store.indexName, FvapiSpec.Store.indexNames,
      FvapiSpec.Store.BranchDenotes, FvapiSpec.Store.literal, FvapiSpec.Store.atom,
      FvapiSpec.Store.Denotes, FvapiSpec.Store.ScalarDenotes]

theorem historyEnvelopeSchema (caller : String) (stream : Fvapi.Store.Stream)
    (range : Fvapi.Store.Range) (level blocks : Nat) (children : List Value)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (streamValid : stream.Valid) (rangeValid : range.Valid) (levelBound : level ≤ 7)
    (blocksPositive : 0 < blocks) (blocksBound : blocks ≤ Fvapi.Store.maxNumber)
    (childrenPositive : 0 < children.length) (childrenBound : children.length ≤ 128)
    (childrenValid : ∀ child ∈ children, FvapiSpec.Store.Denotes FvapiSpec.Store.edgeSchema child) :
    FvapiSpec.Store.Denotes
      (FvapiSpec.Store.envelopeSchema (FvapiSpec.Store.payloadSchema .historyNode))
      (Fvapi.Store.makeEnvelope .historyNode (FvapiSpec.Store.jsonObject [
        ("caller_id", .str caller), ("stream", Fvapi.Store.streamValue stream),
        ("level", .int level), ("first", .int range.first), ("last", .int range.last),
        ("count", .int range.count), ("blocks", .int blocks), ("children", .arr children)])) := by
  have streamShape := streamSchemaDenotes (FvapiSpec.StoreModel.toStream stream)
    ((stream_valid_exact stream).mpr streamValid)
  rw [← nativeStreamValue] at streamShape
  obtain ⟨firstPositive, firstLast, lastBound, countPositive, countBound, endpoints⟩ := rangeValid
  simp [FvapiSpec.Store.envelopeSchema, FvapiSpec.Store.payloadSchema,
    FvapiSpec.Store.historyPayload, FvapiSpec.Store.payload, FvapiSpec.Store.req,
    FvapiSpec.Store.required, FvapiSpec.Store.atom, FvapiSpec.Store.Denotes,
    FvapiSpec.Store.FieldsDenote, FvapiSpec.Store.ScalarDenotes, FvapiSpec.Store.Between,
    Fvapi.Store.makeEnvelope, Value.object, Value.sortMembers, FvapiSpec.Store.jsonObject,
    List.mergeSort, FvapiSpec.Store.member, Fvapi.Store.kindName,
    FvapiSpec.Store.maxNumber] at callerValid streamShape ⊢
  simp only [Fvapi.Store.maxNumber] at blocksBound lastBound countBound
  refine ⟨by decide, by decide, callerValid, streamShape, ?_, ?_, ?_, ?_, ?_,
    by omega, childrenBound, childrenValid⟩ <;> omega

theorem nodeReferenceValid (shape : HashShape hash) (caller : String)
    (stream : Fvapi.Store.Stream) (range : Fvapi.Store.Range) (level blocks : Nat)
    (edges : List Fvapi.Store.NodeEdge)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (streamValid : stream.Valid) (rangeValid : range.Valid) (levelBound : level ≤ 7)
    (blocksPositive : 0 < blocks) (blocksBound : blocks ≤ Fvapi.Store.maxNumber)
    (childrenPositive : 0 < edges.length) (childrenBound : edges.length ≤ 128)
    (childrenValid : ∀ edge ∈ edges,
      FvapiSpec.Store.Denotes FvapiSpec.Store.edgeSchema (NodeText.value edge)) :
    (Fvapi.Store.nodeRef caller hash stream range level blocks edges).erase.Valid := by
  let payload := NodeText.payload caller (Fvapi.Store.streamValue stream) level range.first
    range.last range.count blocks edges
  have schema := historyEnvelopeSchema caller stream range level blocks (edges.map NodeText.value)
    callerValid streamValid rangeValid levelBound blocksPositive blocksBound
    (by simpa using childrenPositive) (by simpa using childrenBound)
    (by simpa using childrenValid)
  have bounded := serializedHistoryBound payload schema
  change Fvapi.Store.Hex 64
    (hash (Fvapi.Store.rangeText caller stream range level blocks edges)).hex ∧
    1 ≤ (Fvapi.Store.rangeText caller stream range level blocks edges).size ∧
    (Fvapi.Store.rangeText caller stream range level blocks edges).size ≤ Fvapi.Store.maxNumber
  rw [Fvapi.Store.rangeText, NodeText.nodeText_exact]
  exact ⟨shape _ bounded, serializedHistoryPositive payload, bounded⟩

theorem edgeSchemaDenotes (range : Fvapi.Store.Range) (blocks : Nat)
    (reference : Fvapi.Store.AnyRecordRef) (rangeValid : range.Valid)
    (blocksPositive : 0 < blocks) (blocksBound : blocks ≤ Fvapi.Store.maxNumber)
    (referenceValid : reference.Valid)
    (kind : reference.kind ∈ [.segment, .historyNode, .indexChunk]) :
    FvapiSpec.Store.Denotes FvapiSpec.Store.edgeSchema
      (Fvapi.Store.edgeValue range blocks reference) := by
  obtain ⟨firstPositive, firstLast, lastBound, countPositive, countBound, endpoints⟩ := rangeValid
  obtain ⟨hex, bytesPositive, bytesBound⟩ := referenceValid
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with kind | kind | kind <;>
    simp [FvapiSpec.Store.edgeSchema, FvapiSpec.Store.refsSchema, FvapiSpec.Store.refSchema,
      FvapiSpec.Store.req, FvapiSpec.Store.required, FvapiSpec.Store.atom, FvapiSpec.Store.literal,
      FvapiSpec.Store.Denotes, FvapiSpec.Store.FieldsDenote, FvapiSpec.Store.BranchDenotes,
      FvapiSpec.Store.ScalarDenotes, Fvapi.Store.edgeValue, Fvapi.Store.refValue,
      Fvapi.Store.jsonObject, Value.object, Value.sortMembers,
      List.mergeSort, FvapiSpec.Store.member,
      kind, Fvapi.Store.kindName, FvapiSpec.Store.kindName]
  all_goals simp only [FvapiSpec.Store.maxNumber, Fvapi.Store.maxNumber] at *
  all_goals exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, countBound⟩,
    ⟨by omega, blocksBound⟩, hex, by omega, bytesBound⟩

theorem summaryExact (parent : Fvapi.Store.Range) (ranges : List Fvapi.Store.Range)
    (exactness : Fvapi.Store.RangesExact parent ranges) : Fvapi.Store.summary ranges = parent := by
  simp only [Fvapi.Store.summary, exactness.2.2.2.1, exactness.2.2.2.2.1,
    exactness.2.2.2.2.2.1, Option.getD_some]

theorem leafValid (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (stream : Fvapi.Store.Stream) (streamValid : stream.Valid)
    (parent : Fvapi.Store.Range) (blocks : List Fvapi.Store.Block)
    (positive : 0 < blocks.length) (cap : blocks.length ≤ 128)
    (ranges : Fvapi.Store.RangesExact parent (blocks.map Fvapi.Store.Block.range))
    (elements : ∀ block ∈ blocks, block.stream = stream ∧ block.ref.Valid ∧
      (match stream with
      | .checkpoint _ => block.ref.kind = .indexChunk | _ => block.ref.kind = .segment)) :
    (Fvapi.Store.leaf caller hash stream blocks).Valid := by
  rw [Fvapi.Store.leaf, summaryExact parent _ ranges]
  apply Fvapi.Store.Directory.Valid.leaf
  · apply nodeReferenceValid shape caller stream parent 0 blocks.length
      (blocks.map fun block => Fvapi.Store.rangeEdge block.range 1 block.ref)
      callerValid streamValid ranges.2.1 (by decide) positive
    · have maximum : 128 ≤ Fvapi.Store.maxNumber := by decide
      exact Nat.le_trans cap maximum
    · simpa only [List.length_map] using positive
    · simpa only [List.length_map] using cap
    · intro child member
      obtain ⟨block, sourceMember, rfl⟩ := List.mem_map.mp member
      obtain ⟨_, valid, kind⟩ := elements block sourceMember
      have allowed : block.ref.kind ∈ [.segment, .historyNode, .indexChunk] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        cases stream <;> first | exact Or.inl kind | exact Or.inr (Or.inr kind)
      exact edgeSchemaDenotes block.range 1 block.ref
        (ranges.2.2.1 _ (List.mem_map.mpr ⟨block, sourceMember, rfl⟩)) (by decide)
        (by decide) valid allowed
  · exact positive
  · exact cap
  · exact ranges
  · intro block member
    cases stream <;> exact elements block member

theorem summaryRangesExact (ranges : List Fvapi.Store.Range) (nonempty : ranges ≠ [])
    (valid : ∀ range ∈ ranges, range.Valid) (adjacent : Fvapi.Store.AdjacentRanges ranges)
    (bounded : (ranges.map Fvapi.Store.Range.count).sum ≤ Fvapi.Store.maxNumber) :
    Fvapi.Store.RangesExact (Fvapi.Store.summary ranges) ranges := by
  induction ranges with
  | nil => exact False.elim (nonempty rfl)
  | cons head rest ih =>
    cases rest with
    | nil =>
      have headValid := valid head (by simp)
      simpa [Fvapi.Store.summary, Fvapi.Store.RangesExact, Fvapi.Store.AdjacentRanges]
        using headValid
    | cons next tail =>
      have tailBound : ((next :: tail).map Fvapi.Store.Range.count).sum ≤
          Fvapi.Store.maxNumber := by
        simp only [List.map_cons, List.sum_cons] at bounded ⊢
        omega
      have tailExact := ih (by simp)
        (fun range member => valid range (List.mem_cons_of_mem head member)) adjacent.2 tailBound
      have summarySplit : Fvapi.Store.summary (head :: next :: tail) =
          ⟨head.first, (Fvapi.Store.summary (next :: tail)).last,
            head.count + (Fvapi.Store.summary (next :: tail)).count⟩ := by
        simp only [Fvapi.Store.summary, List.head?_cons, List.getLast?_cons_cons,
          Option.map_some, Option.getD_some, List.map_cons, List.sum_cons]
      have tailFirst : (Fvapi.Store.summary (next :: tail)).first = next.first := by
        simp only [Fvapi.Store.summary, List.head?_cons, Option.map_some, Option.getD_some]
      have rangeValid : (Fvapi.Store.summary (head :: next :: tail)).Valid := by
        obtain ⟨firstPositive, firstLast, _, countPositive, _, endpoints⟩ := valid head (by simp)
        obtain ⟨_, tailFirstLast, tailLastBound, _, _, tailEndpoints⟩ := tailExact.2.1
        have gap : head.last + 1 = next.first := adjacent.1
        have countBound : head.count + (Fvapi.Store.summary (next :: tail)).count ≤
            Fvapi.Store.maxNumber := by
          simpa only [Fvapi.Store.summary, List.map_cons, List.sum_cons] using bounded
        rw [summarySplit]
        simp only [Fvapi.Store.Range.Valid]
        exact ⟨firstPositive, by omega, tailLastBound, by omega, countBound, by omega⟩
      refine ⟨by simp, rangeValid, valid, ?_, ?_, rfl, adjacent⟩
      · simp only [Fvapi.Store.summary, List.head?_cons, Option.map_some, Option.getD_some]
      · simpa only [List.getLast?_cons_cons, summarySplit] using tailExact.2.2.2.2.1

#print axioms summaryRangesExact
#print axioms leafValid
#print axioms summaryExact
#print axioms edgeSchemaDenotes
#print axioms nodeReferenceValid
#print axioms streamSchemaDenotes
#print axioms historyEnvelopeSchema
#print axioms sha256Shape
#print axioms serializedHistoryBound
#print axioms serializedHistoryPositive

end FvapiProof.Store.History
