import FvapiSpec.Store.Formats
import FvapiProof.Store.Formats.Bridge
import FvapiProof.Store.Formats.Codec
import FvapiProof.Store.Formats.Fixtures
import FvapiProof.Store.Formats.Graph
import FvapiProof.Store.Formats.Bounds
import FvapiProof.Store.Formats.Cache
import FvapiProof.Store.Formats.Profile
import FvapiProof.Store.Formats.CrossRecord
import FvapiProof.Store.Formats.Delivery
import FvapiProof.Store.Formats.Meaning
import FvapiProof.Store.Formats.History
import FvapiProof.Store.Formats.Generation
import FvapiProof.Store.Formats.Directory
import FvapiProof.Store.Formats.HistoryAt
import FvapiProof.Store.Formats.FullChecks
import FvapiProof.Store.Formats.Construction

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats

theorem envelope_exact : ∀ base, FvapiSpec.Store.EnvelopeExactFor (bindFormats base) := by
  intro base
  refine ⟨?_, ?_, ?_⟩
  · intro kind bytes result
    simpa only [bindFormats, kind_forward] using
      decode_record_exact (Convert.kindBack kind) bytes result
  · intro kind payload _
    simpa only [bindFormats, kind_forward] using
      encode_record_exact (Convert.kindBack kind) payload
  · intro hash ref source result
    exact read_object_exact hash ref source result

theorem current_exact : ∀ base, FvapiSpec.Store.CurrentExactFor (bindFormats base) := by
  intro base
  constructor
  · intro bytes result
    exact decode_current_exact bytes result
  · intro value _ _
    exact encode_current_exact value

#print axioms envelope_exact
#print axioms current_exact

end FvapiProof.Store.Formats
