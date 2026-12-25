import Fvapi.Store.IndexParts

namespace Fvapi.Store

/-- SW-K2 size cache (scientist-22 F1): one kind's map from a stored chunk's digest to its item
count, over the sidecar's clean parts (writer-only; pins clear it; empty after genesis + every
open). A crossing reads a clean part's block count here on a hit instead of walking its items. -/
abbrev ChunkSizes := Std.TreeMap String Nat compare

structure IndexSizes where
  entries : ChunkSizes := {}
  entryHeads : ChunkSizes := {}
  spec : ChunkSizes := {}
  digest : ChunkSizes := {}
  subject : ChunkSizes := {}
  rows : ChunkSizes := {}
  openMiss : ChunkSizes := {}
  idempotency : ChunkSizes := {}

def IndexSizes.get (sizes : IndexSizes) : IndexKind → ChunkSizes
  | .entries => sizes.entries | .entryHeads => sizes.entryHeads | .spec => sizes.spec
  | .digest => sizes.digest | .subject => sizes.subject | .rows => sizes.rows
  | .openMiss => sizes.openMiss | .idempotency => sizes.idempotency

def IndexSizes.set (sizes : IndexSizes) (kind : IndexKind) (map : ChunkSizes) : IndexSizes :=
  match kind with
  | .entries => { sizes with entries := map } | .entryHeads => { sizes with entryHeads := map }
  | .spec => { sizes with spec := map } | .digest => { sizes with digest := map }
  | .subject => { sizes with subject := map } | .rows => { sizes with rows := map }
  | .openMiss => { sizes with openMiss := map }
  | .idempotency => { sizes with idempotency := map }

/-- A part's block count: a clean part's cached count, else its item list's length (a dirty part
is encoded, so its walk is paid there; a clean part absent from the map = the first crossing after
an open). -/
def partSize (sizes : ChunkSizes) (part : IndexPart) : Nat :=
  match part.ref with
  | some reference => (sizes.get? reference.digest.hex).getD part.items.length
  | none => part.items.length

end Fvapi.Store
