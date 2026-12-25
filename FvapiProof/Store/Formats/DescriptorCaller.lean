import FvapiSpec.Store.Graph

namespace FvapiProof.Store.Formats

open FvapiSpec.Store Fvapi.Json

/-- E-A52 regression law (E-A27): a represented provisioned descriptor's payload names the
founder. Its firing counterexample against the pre-repair branch = commit before this one. -/
theorem descriptorMeaningCallerFounder (s : State) (address : AddressMap) (w : World)
    (r : AnyRecordRef) (p : Value) (meaning : Meaning s address w (.descriptor r) r p) :
    textAt p "caller_id" = s.founder := meaning.2.2.2.2

#print axioms descriptorMeaningCallerFounder

end FvapiProof.Store.Formats
