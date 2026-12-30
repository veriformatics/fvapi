import Fvapi.Store.ProposalBy
import FvapiRef.Store.Apply

namespace Fvapi.Store

open Fvapi.Json

def StateOracle.frozen (s : State) : StateOracle where
  latestRow := Fvapi.Store.latestRow s
  coalescingRow := Fvapi.Store.coalescingRow s
  openBinding old u := Decidable.decide (OpenBindingPreserved s old u)
  idempotentOrigin := Fvapi.Store.idempotentOrigin s
  allocatedHas := Fvapi.Store.allocatedHas s
  entryAt := Fvapi.Store.entryAt s
  latestEntryRevision := Fvapi.Store.latestEntryRevision s
  deliveryDuplicate receipt := s.deliveries.any fun pair => Decidable.decide (pair.2 = receipt)
  committedChallenge receipt := Decidable.decide (CommittedChallenge s receipt)
  issueEntryRetained receipt := Decidable.decide (IssueEntryRetained s receipt)
  basisInvalid c := Decidable.decide (Fvapi.Store.basisInvalid s c)
  descriptorHas ref := Decidable.decide (ref ∈ s.descriptors)
  overflowing := overflowingOf
  attemptAppend old a := Decidable.decide (AttemptAppend old a)
  updateShape old u now := Decidable.decide (updateRow s old u now).Shape
  admitShape old a now := Decidable.decide (admitRow s old a now).Shape

end Fvapi.Store
