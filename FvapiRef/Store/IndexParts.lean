import Fvapi.Store.IndexParts
import FvapiRef.Store.Views

namespace Fvapi.Store

open Fvapi.Json

def IndexChunks.flatten (chunks : IndexChunks) : List IndexItem :=
  chunks.parts.toList.flatMap fun entry => entry.2.items

/-- E-A56 P23 + the sidecar's canonical bounds and `short` record. -/
def IndexChunks.wellFormed (chunks : IndexChunks) : Bool :=
  let entries := chunks.parts.toList
  let sizes := entries.map fun entry => entry.2.items.length
  sizes.all (fun n => 0 < n && n ≤ 1024) && (sizes.filter (· < 512)).length ≤ 1 &&
    (entries.zipIdx.all fun (entry, i) => entry.1 == partBound (i == 0) entry.2.items) &&
    chunks.short == (entries.find? fun entry => entry.2.items.length < 512).map Prod.fst

/-- Startup (both routes): the covered partition of the kind's selected checkpoint, then the
effects after its covered prefix = the writer's exact edit sequence since that checkpoint. -/
def IndexChunks.ofStartup (kind : IndexKind) (state : State) (covered : Nat)
    (blocks : List Block) : IndexChunks :=
  let restricted := restrict state covered
  (IndexChunks.ofCovered (index restricted kind) blocks).extend kind
    (state.entries.drop restricted.entries.length)
    (state.revisions.drop restricted.revisions.length)
    (state.origins.drop restricted.origins.length)

end Fvapi.Store
