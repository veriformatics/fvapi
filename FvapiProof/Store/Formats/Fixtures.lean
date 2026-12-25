import FvapiProof.Store.Formats.Codec

namespace FvapiProof.Store.Formats

open Fvapi.Json FvapiSpec.Store

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

attribute [local simp] makeEnvelope jsonObject refValue RecordRef.erase
  Fixtures.genesis Fixtures.compatibility Fixtures.emptyHead Fixtures.emptyView
  Fixtures.current Fixtures.genesisReference Fixtures.genesisAddress indexNames
  List.mergeSort List.MergeSort.Internal.splitInTwo List.splitAt List.splitAt.go

theorem genesis_fixture_encoding : FvapiSpec.StoreCoherence.GenesisFixtureEncoding := by
  have valid : FvapiSpec.Json.Valid (makeEnvelope .generation Fixtures.genesis) := by
    unfold FvapiSpec.Json.Valid
    simp <;> decide
  have fields : Denotes (envelopeSchema .object) (makeEnvelope .generation Fixtures.genesis) := by
    apply (schema_exact (Fvapi.Store.envelopeSchema .object) _).mp
    simp <;> decide
  have admissible : PayloadAdmissible .generation Fixtures.genesis := by
    apply (payload_admissible .generation _).mp
    simp <;> decide
  refine ⟨makeEnvelope .generation Fixtures.genesis, ?_, ?_, ?_, admissible⟩
  · exact ⟨FvapiProof.Json.round_trip _ valid, valid, rfl, fields, by simp <;> decide⟩
  · unfold Supported
    simp <;> decide
  · simp <;> decide

theorem current_fixture_encoding : FvapiSpec.StoreCoherence.CurrentFixtureEncoding := by
  have valid : FvapiSpec.Json.Valid (Fixtures.current Fixtures.genesisReference) := by
    unfold FvapiSpec.Json.Valid
    simp <;> decide
  have fields : Denotes currentSchema (Fixtures.current Fixtures.genesisReference) := by
    apply (schema_exact Fvapi.Store.currentSchema _).mp
    simp <;> decide
  exact ⟨FvapiProof.Json.round_trip _ valid, valid, rfl, fields⟩

#print axioms genesis_fixture_encoding
#print axioms current_fixture_encoding

end FvapiProof.Store.Formats
