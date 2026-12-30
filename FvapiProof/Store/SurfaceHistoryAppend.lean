import FvapiProof.Store.AppendExact
import FvapiProof.Store.SurfaceApplyConformance

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel FvapiSpec.Store.Formats FvapiProof.Store.History

/-- The append half of HistoryExactFor for the shipped `appendDirectory`. E-A28 keeps
`Sha256Output32` and the validated outer node caller as visible premises. -/
theorem historyAppendExact (shape : Sha256Output32) (caller : String)
    (callerValid : ScalarDenotes .token (.str caller)) (base : PureSurface) :
    HistoryAppendExactFor (bindHistory caller base) := by
  intro old added oldValid
  have nativeValid : (fromHead old).Valid :=
    (FvapiProof.Store.Formats.head_valid_exact (fromHead old)).mp
      (by simpa only [headSpecRoundTrip] using oldValid)
  have specAdded : (added.map fromBlock).map toBlock = added := by
    simp [List.map_map, Function.comp_def]
  have toSpec : ∀ final, Fvapi.Store.AppendDirectory (fromHead old) final (added.map fromBlock) →
      AppendDirectory old (toHead final) added := by
    intro final relation
    have mapped := (appendRelationTo (fromHead old) final (added.map fromBlock)).mpr relation
    rwa [headSpecRoundTrip, specAdded] at mapped
  constructor
  · rintro ⟨next, relation⟩
    have nativeRelation :
        Fvapi.Store.AppendDirectory (fromHead old) (fromHead next) (added.map fromBlock) := by
      apply (appendRelationTo _ _ _).mp
      simpa only [headSpecRoundTrip, specAdded] using relation
    obtain ⟨fit, blocksBound, countBound⟩ := fitOfRelation _ _ _ nativeRelation
    obtain ⟨actual, run, actualRelation, -, -⟩ :=
      appendDirectoryFits (sha256Shape shape) caller callerValid (fromHead old)
        (added.map fromBlock) nativeValid fit (by simpa using blocksBound) countBound
    refine ⟨toHead actual, ?_, toSpec actual actualRelation⟩
    change ((Fvapi.Store.appendDirectory caller Fvapi.Store.sha256 (fromHead old)
      (added.map fromBlock)).mapError toError).map toHead = _
    rw [run]
    rfl
  · intro absent
    change ((Fvapi.Store.appendDirectory caller Fvapi.Store.sha256 (fromHead old)
      (added.map fromBlock)).mapError toError).map toHead = _
    rw [appendDirectoryRefuses (sha256Shape shape) caller callerValid _ _ nativeValid
      (fun final relation => absent _ (toSpec final relation))]
    rfl

#print axioms historyAppendExact

end FvapiProof.Store.Model
