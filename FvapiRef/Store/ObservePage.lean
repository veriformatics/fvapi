import Fvapi.Store.ObservePage
import FvapiRef.Store.ObserveReply

namespace Fvapi.Store.ObservePage

open Fvapi.Json

/-- SW-N26s c2: `scan` over at most `n` rows: each row's width (a `files` row's closed form, else
its value built, measured and dropped) + its part's length; no value list, no digest of a file of at
most `maxNumber` bytes. -/
def scanR (id name : String) (total position limit : Nat) (attached : Bool) :
    Nat → Nat → Nat → Nat → Nat → Option Nat → List ObserveRows.Row → Option Nat
  | 0, _, _, _, _, best, _ => best
  | _ + 1, _, _, _, _, best, [] => best
  | n + 1, k, items, metas, data, best, r :: rest =>
    let items := items + r.width
    let (metas, data) := addPart position k metas data r.part?
    let (header, bytes) := costAt id name total position attached k items metas data
    let best := if header ≤ limit ∧ header + bytes ≤ limit then some k else best
    scanR id name total position limit attached n (k + 1) items metas data best rest

/-- SW-N26s c2: `pageCount` over the window's rows (`FvapiProof.Store.N26Rows`: = `pageCount` of
their values + parts). -/
def pageCountR (id name : String) (total position limit : Nat) (rows : List ObserveRows.Row) :
    Option Nat :=
  if total ≤ position then some 0
  else scanR id name total position limit (rows.any (·.part?.isSome))
    (min (total - position) DevTransfer.pageItems) 1 0 0 0 none rows

/-- SW-N26s c2: `sourcePage` as a plan over rows: the window's rows read once from the frozen
source and counted (`pageCountR`); the page = the first `count` (no value built, no copy). -/
def sourceRowsPlan (source : DevTransfer.ObsSource) (id name : String)
    (chunk total position limit : Nat) : Option ObserveEmit.PagePlan :=
  let regions : ObservePages.Regions :=
    ⟨source.live, source.stable, source.liveParts, source.stableParts⟩
  let rows := ObserveRows.sectionRows source.machine source.acks source.accepted chunk regions
    name position (min (total - position) DevTransfer.pageItems)
  (pageCountR id name total position limit rows).map fun count =>
    ⟨id, name, total, position, count, rows⟩

/-- The frozen reply a plan stands for. -/
def FramePlan.denote : FramePlan → Value × List DevProtocol.Attachment
  | .reply r => r.denote
  | .page pp => (DevRender.ok "diagnostic-page" (pageValueOf pp.id pp.name pp.total pp.position
      pp.count ((pp.rows.take pp.count).map ObserveRows.Row.build)),
    pageAtts pp.position (pp.rows.filterMap ObserveRows.Row.part?) pp.count)
  | .batch bp =>
    let rows := match bp.cache with
      | some rows => rows
      | none => ObserveEmit.readRows bp.position bp.count bp.src
    (DevRender.ok "diagnostic-page" (pageValueOf bp.id bp.name bp.total bp.position bp.count
      ((rows.take bp.count).map ObserveRows.Row.build)),
      pageAtts bp.position (rows.filterMap ObserveRows.Row.part?) bp.count)

end Fvapi.Store.ObservePage
