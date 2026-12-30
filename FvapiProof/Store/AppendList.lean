import FvapiProof.Store.AppendTop

open private Fvapi.Store.appendBlock from Fvapi.Store.History
open private FvapiProof.Store.History.expectedBlockKind from FvapiProof.Store.AppendTop

namespace FvapiProof.Store.History

open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

def AddedBlocksFit (stream : Fvapi.Store.Stream) : Nat → List Fvapi.Store.Block → Prop
  | _, [] => True
  | count, block :: rest => block.stream = stream ∧ block.range.first = count + 1 ∧
      block.range.Valid ∧ block.ref.Valid ∧
      block.ref.kind = FvapiProof.Store.History.expectedBlockKind stream ∧
      AddedBlocksFit stream (count + block.range.count) rest

theorem headRootExistsOfCount (head : Fvapi.Store.Head) (valid : head.Valid)
    (positive : 0 < head.count) : ∃ directory, head.root = some directory := by
  rcases valid.2 with empty | ⟨directory, selected, _⟩
  · omega
  · exact ⟨directory, selected⟩

theorem headRootBlocks (head : Fvapi.Store.Head) (valid : head.Valid)
    (directory : Fvapi.Store.Directory) (selected : head.root = some directory) :
    head.blocks = directory.blocks := by
  rcases valid.2 with ⟨empty, _, _⟩ | ⟨actual, found, _, _, _, blocks⟩
  · rw [empty] at selected
    cases selected
  · have same := Option.some.inj (found.symm.trans selected)
    cases same
    exact blocks

theorem appendHeadRefl (head : Fvapi.Store.Head) (valid : head.Valid) :
    Fvapi.Store.AppendDirectory head head [] := by
  refine ⟨valid, valid, rfl, by simp, by simp, ?_⟩
  intro before beforeAt after afterAt
  have same := Option.some.inj ((Option.mem_def.mp beforeAt).symm.trans
    (Option.mem_def.mp afterAt))
  cases same
  intro object member _
  exact member

theorem appendHeadTrans (old middle next : Fvapi.Store.Head)
    (firstAdded secondAdded : List Fvapi.Store.Block)
    (first : Fvapi.Store.AppendDirectory old middle firstAdded)
    (second : Fvapi.Store.AppendDirectory middle next secondAdded)
    (middleRoot : ∃ directory, middle.root = some directory)
    (monotone : old.blocks ≤ middle.blocks) :
    Fvapi.Store.AppendDirectory old next (firstAdded ++ secondAdded) := by
  obtain ⟨mid, midAt⟩ := middleRoot
  refine ⟨first.1, second.2.1, first.2.2.1.trans second.2.2.1, ?_, ?_, ?_⟩
  · rw [← List.append_assoc, first.2.2.2.1]
    exact second.2.2.2.1
  · intro block member
    rcases List.mem_append.mp member with before | after
    · exact first.2.2.2.2.1 block before
    · exact (second.2.2.2.2.1 block after).trans first.2.2.1.symm
  · intro before beforeAt after afterAt
    have middleMember : mid ∈ middle.root := Option.mem_def.mpr midAt
    have shareFirst := first.2.2.2.2.2 before beforeAt mid middleMember
    have shareSecond := second.2.2.2.2.2 mid middleMember after afterAt
    have oldBlocks := headRootBlocks old first.1 before (Option.mem_def.mp beforeAt)
    have midBlocks := headRootBlocks middle first.2.1 mid midAt
    intro object member sealed
    apply shareSecond object (shareFirst object member sealed)
    omega

theorem appendDirectoryFits (shape : HashShape hash) (caller : String)
    (callerValid : FvapiSpec.Store.ScalarDenotes .token (.str caller))
    (head : Fvapi.Store.Head) (added : List Fvapi.Store.Block) (valid : head.Valid)
    (fit : AddedBlocksFit head.stream head.count added)
    (blocksBound : head.blocks + added.length ≤ Fvapi.Store.maxNumber)
    (countBound : head.count + (added.map Fvapi.Store.Block.range |>.map
      Fvapi.Store.Range.count).sum ≤ Fvapi.Store.maxNumber) :
    ∃ next, Fvapi.Store.appendDirectory caller hash head added = .ok next ∧
      Fvapi.Store.AppendDirectory head next added ∧
      next.count = head.count + (added.map Fvapi.Store.Block.range |>.map
        Fvapi.Store.Range.count).sum ∧ next.blocks = head.blocks + added.length := by
  induction added generalizing head with
  | nil =>
    exact ⟨head, rfl, appendHeadRefl head valid, by simp, by simp⟩
  | cons block rest ih =>
    obtain ⟨sameStream, first, blockRange, blockRef, kind, tailFit⟩ := fit
    simp only [List.length_cons] at blocksBound
    simp only [List.map_cons, List.sum_cons] at countBound
    obtain ⟨middle, blockRun, blockRelation, middleCount, middleBlocks⟩ :=
      appendBlockExact shape caller callerValid head block valid sameStream first blockRange
        blockRef (by
          cases streamAt : head.stream <;>
            simpa [FvapiProof.Store.History.expectedBlockKind, streamAt] using kind)
        (by omega) (by omega)
    have streamSame : middle.stream = head.stream := blockRelation.2.2.1.symm
    have suffixFit : AddedBlocksFit middle.stream middle.count rest := by
      rw [streamSame, middleCount]
      exact tailFit
    obtain ⟨next, suffixRun, suffixRelation, nextCount, nextBlocks⟩ :=
      ih middle blockRelation.2.1 suffixFit (by omega) (by omega)
    have positive : 0 < middle.count := by
      have countPositive := blockRange.2.2.2.1
      omega
    have relation := appendHeadTrans head middle next [block] rest blockRelation suffixRelation
      (headRootExistsOfCount middle blockRelation.2.1 positive) (by omega)
    refine ⟨next, ?_, by simpa using relation, ?_, ?_⟩
    · have nativeSuffix : rest.foldlM (Fvapi.Store.appendBlock caller hash) middle = .ok next :=
        suffixRun
      simp only [Fvapi.Store.appendDirectory, List.foldlM_cons, blockRun, Bind.bind, Except.bind]
      exact nativeSuffix
    · simp only [List.map_cons, List.sum_cons]
      omega
    · simp only [List.length_cons]
      omega

#print axioms appendHeadRefl
#print axioms appendHeadTrans
#print axioms appendDirectoryFits

end FvapiProof.Store.History
