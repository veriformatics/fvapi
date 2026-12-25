import FvapiProof.Store.Formats.History
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

theorem logical_ref_beq (left right : Fvapi.Store.LogicalRef) :
    (toLogicalRef left == toLogicalRef right) = (left == right) := by
  change decide (toLogicalRef left = toLogicalRef right) = decide (left = right)
  have exact : toLogicalRef left = toLogicalRef right ↔ left = right := by
    constructor
    · intro same
      simpa only [logicalRefRoundTrip] using congrArg fromLogicalRef same
    · intro same
      rw [same]
  simp only [exact]

theorem logical_contains_exact (values : List Fvapi.Store.LogicalRef)
    (reference : Fvapi.Store.LogicalRef) :
    (values.map toLogicalRef).contains (toLogicalRef reference) = values.contains reference := by
  simp only [List.contains_eq_any_beq, List.any_map, Function.comp_def, logical_ref_beq]

theorem introduced_generation_exact (state : Fvapi.Store.State)
    (reference : Fvapi.Store.LogicalRef) :
    introducedGeneration (toState state) (toLogicalRef reference) =
      Fvapi.Store.introducedGeneration state reference := by
  simp only [introducedGeneration, Fvapi.Store.introducedGeneration, chron_eq, toState,
      List.find?_map, ←
    FvapiProof.Store.Hist.find?_eq,
    Function.comp_def, toEvent, logical_contains_exact, Option.map_map]

theorem expected_stream_generation_exact (state : Fvapi.Store.State)
    (stream : Fvapi.Store.Stream) (position : Nat) :
    ExpectedStreamGeneration (toState state) (toStream stream) position =
      Fvapi.Store.expectedStreamGeneration state stream position := by
  by_cases zero : position = 0
  · simp [ExpectedStreamGeneration, Fvapi.Store.expectedStreamGeneration, zero]
  · cases stream with
    | authority =>
      simp only [ExpectedStreamGeneration, Fvapi.Store.expectedStreamGeneration, zero,
        toStream, ite_false, chron_eq, toState, List.getElem?_map,
        ← FvapiProof.Store.Hist.getElem?_eq,
          Option.map_map, Function.comp_def, toEvent]
    | requests =>
      simp only [ExpectedStreamGeneration, Fvapi.Store.expectedStreamGeneration, zero,
        toStream, ite_false, chron_eq, toState, List.getElem?_map,
        ← FvapiProof.Store.Hist.getElem?_eq,
          Option.bind_map, Function.comp_def,
        toAudit]
      exact congrArg (fun f => state.audits[position - 1]?.bind f)
        (funext fun audit => introduced_generation_exact state (.audit audit.ordinal))
    | answers =>
      simp only [ExpectedStreamGeneration, Fvapi.Store.expectedStreamGeneration, zero,
        toStream, ite_false, chron_eq, toState, List.getElem?_map,
        ← FvapiProof.Store.Hist.getElem?_eq,
          Option.bind_map, Function.comp_def,
        toAnswer]
      exact congrArg (fun f => state.answers[position - 1]?.bind f)
        (funext fun answer => introduced_generation_exact state (.answer answer.caller answer.id))
    | changes =>
      simp only [ExpectedStreamGeneration, Fvapi.Store.expectedStreamGeneration, zero,
        toStream, ite_false, chron_eq, toState, List.getElem?_map,
        ← FvapiProof.Store.Hist.getElem?_eq,
          Option.bind_map, Function.comp_def, toRow]
      exact congrArg (fun f => state.revisions[position - 1]?.bind f)
        (funext fun row => introduced_generation_exact state (.row row.caller row.id row.revision))
    | attempts caller id =>
      simp only [ExpectedStreamGeneration, Fvapi.Store.expectedStreamGeneration, zero,
        toStream, ite_false, chron_eq, toState, List.find?_map, ← FvapiProof.Store.Hist.find?_eq,
          Function.comp_def, toRow, List.length_map, FvapiProof.Store.Hist.length_eq,
        Option.bind_map]
      exact congrArg (fun f => (state.revisions.find? fun row =>
          row.caller == caller && row.id == id &&
            decide (position ≤ row.attempts.toList.length)).bind f)
        (funext fun row => introduced_generation_exact state (.row caller id row.revision))
    | evidence entry =>
      simpa only [ExpectedStreamGeneration, Fvapi.Store.expectedStreamGeneration, zero,
        toStream, ite_false, toLogicalRef] using
        introduced_generation_exact state (.admission entry)
    | checkpoint _ => simp [ExpectedStreamGeneration, Fvapi.Store.expectedStreamGeneration,
        zero, toStream]

#print axioms introduced_generation_exact
#print axioms expected_stream_generation_exact

end FvapiProof.Store.Formats
