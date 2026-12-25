import FvapiProof.Store.SurfaceBatchExact
import FvapiProof.Store.Model.PreservesComplete

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

/-- Closed preservation discharges the serial dependency, not an extra caller premise. -/
theorem typedFieldsExact (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (laws : policy.Laws) (base : PureSurface) :
    TypedProposalExactFor policy (bindPublicFields implementation (bindTypedFields implementation
      base)) :=
  typedFieldsExactOfPreserves applyPreserves implementation policy bridge laws base

theorem publicBatchFieldsExact (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (base : PureSurface) (laws : policy.Laws) :
    BatchExactFor policy (bindPublicFields implementation base) :=
  publicBatchFieldsExactOfPreserves applyPreserves implementation policy bridge base laws

/-- Preservation needs no policy law (`applyPreservesWithoutLaws`) ⇒ both fields are exact at every
bridged policy, a lawless one (the development driver's allow-all policy) included. -/
theorem typedFieldsExactLawless (implementation : Fvapi.Store.OwnerPolicy) (policy : OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (base : PureSurface) :
    TypedProposalExactFor policy (bindPublicFields implementation (bindTypedFields implementation
      base)) :=
  typedFieldsExactOfApply implementation policy base (applyPreservesWithoutLaws policy)
    (privateApplyExact implementation policy bridge)

theorem publicBatchFieldsExactLawless (implementation : Fvapi.Store.OwnerPolicy)
    (policy : OwnerPolicy) (bridge : OwnerBridge implementation policy) (base : PureSurface) :
    BatchExactFor policy (bindPublicFields implementation base) :=
  publicBatchFieldsExactOfPrivateApply implementation policy base (applyPreservesWithoutLaws policy)
    (privateApplyExact implementation policy bridge)

#print axioms typedFieldsExact
#print axioms publicBatchFieldsExact
#print axioms typedFieldsExactLawless
#print axioms publicBatchFieldsExactLawless

end FvapiProof.Store.Model
