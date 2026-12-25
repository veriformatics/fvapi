import FvapiProof.Store.SurfaceStreams

namespace FvapiProof.Store.Model

open FvapiSpec.Store

/-- Empty heads retain the same stream scalar domain as nonempty heads. -/
theorem emptyAttemptsHeadValid (caller row : String)
    (callerValid : ScalarDenotes .token (.str caller)) (rowValid : Hex 32 row) :
    (Head.mk (.attempts caller row) 0 0 none).Valid :=
  FvapiProof.Store.Formats.valid_empty_attempts_reviewed caller row callerValid rowValid

theorem singletonHistoryAppendable (stream : Stream) (blockRef : AnyRecordRef)
    (historyRef : RecordRef .historyNode) (streamValid : stream.Valid) (blockValid : blockRef.Valid)
    (historyValid : historyRef.erase.Valid)
    (kind : match stream with
      | .checkpoint _ => blockRef.kind = .indexChunk
      | _ => blockRef.kind = .segment) :
    ∃ next, AppendDirectory (Head.mk stream 0 0 none) next
      [Block.mk stream ⟨1, 1, 1⟩ blockRef] := by
  let block : Block := ⟨stream, ⟨1, 1, 1⟩, blockRef⟩
  let directory := Directory.leaf historyRef stream ⟨1, 1, 1⟩ [block]
  have rangeValid : Range.Valid ⟨1, 1, 1⟩ := by simp [Range.Valid, maxNumber]
  have ranges : RangesExact ⟨1, 1, 1⟩ [⟨1, 1, 1⟩] := by
    simp [RangesExact, rangeValid, AdjacentRanges]
  have valid : directory.Valid := by
    apply Directory.Valid.leaf historyValid (by simp) (by simp)
    · exact ranges
    · intro selected member
      have equal : selected = block := List.mem_singleton.mp member
      subst selected
      refine ⟨rfl, blockValid, ?_⟩
      cases stream <;> simpa only [block] using kind
  have rootValid : directory.RootValid := by
    exact ⟨valid, rfl, by simp [directory, Directory.blocks, maxNumber], Or.inl rfl, trivial⟩
  refine ⟨⟨stream, 1, 1, some directory⟩, ⟨streamValid, Or.inl ⟨rfl, rfl, rfl⟩⟩,
    ⟨streamValid, Or.inr ⟨directory, rfl, rootValid, rfl, rfl, rfl⟩⟩, rfl, ?_, ?_, ?_⟩
  · simp [directory, Directory.flatten, block]
  · simp
  · simp

end FvapiProof.Store.Model
