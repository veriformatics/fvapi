import FvapiProof.Store.K2CleanStartup
import FvapiProof.Store.StartupBind
import FvapiProof.Store.SurfaceBatchExact
import FvapiProof.Store.Model.PreservesComplete
import FvapiProof.Store.N6Chain
import FvapiProof.Store.ModelDemand
import FvapiProof.Store.F2History
import FvapiProof.Store.F2Codec

open private Fvapi.Store.CandidateData.objects Fvapi.Store.objectAddress
  from Fvapi.Store.Candidates

/-! Store walks SW-K2 F2 (reviewer-25 F2; statements reviewed by reviewer-28): the root's stored
authority history selects the bindings the writer encodes through. `AuthorityStored` = the
generation at the root's reference names the cached authority head, the production reader returns
exactly that head, and it reads back the state's authority under the root's bindings; any map the
stored history selects then agrees with the root's bindings on every authority root. -/
namespace FvapiProof.Store.F2Authority

open Fvapi.Store FvapiProof.Store.K2Clean FvapiProof.Store.F2History

/-- Bindings that only grow keep a bound name's address. -/
theorem address_keeps {a b : CandidateData} (keeps : LogicalKeeps a b) {l : LogicalRef}
    (bound : BoundIn a l) : b.address l = a.address l := by
  obtain ⟨r, found⟩ := bound
  rw [address_of_found (keeps l r found), address_of_found found]

/-- The event encoder reads the address map through the event's roots alone: data whose bindings
grow encodes an event whose roots are bound alike. -/
theorem eventValue_keeps {a b : CandidateData} (keeps : LogicalKeeps a b) {e : Event}
    (bound : ∀ l ∈ e.roots, BoundIn a l) : eventValue b.address e = eventValue a.address e := by
  have roots : e.roots.map (fun ref => (rootMember ref, refValue (b.address ref))) =
      e.roots.map (fun ref => (rootMember ref, refValue (a.address ref))) :=
    List.map_congr_left fun ref member => by rw [address_keeps keeps (bound ref member)]
  simp only [eventValue, roots]

section RoundTrip

theorem envelope_payload (kind : Kind) (p : Fvapi.Json.Value) :
    field (makeEnvelope kind p) "payload" = p := by
  simp [makeEnvelope, field, FvapiProof.Store.StartupProject.member_object]

theorem decodePayload_ok {expected : Kind} {w v : Fvapi.Json.Value}
    (ran : decodePayload expected w = .ok v) : v = field w "payload" := by
  unfold decodePayload at ran
  repeat' split at ran
  all_goals first
    | (simp only [Except.ok.injEq] at ran
       exact ran.symm)
    | cases ran

/-- A record `putRecord` accepted decodes back to its exact payload: the decoder's canonicality
check makes the printed envelope + the decoded one the same bytes, and shipped `print` is injective
on every value (`F2Codec.print_injective`; no premise on the payload's integers). -/
theorem decodeRecord_encode {kind : Kind} {p v : Fvapi.Json.Value}
    (decoded : decodeRecord kind (encodeRecord kind p) = .ok v) : v = p := by
  unfold decodeRecord at decoded
  split at decoded
  · cases decoded
  · rename_i w _
    split at decoded
    · rename_i generic
      have vIs := decodePayload_ok decoded
      have same := FvapiProof.Store.F2Codec.print_injective generic.1.symm
      rw [vIs, same]
      exact envelope_payload kind p
    · cases decoded

/-- `putRecord`'s write reads back through the candidate world: the stored reference names the
kind, and the world decodes the exact payload. -/
theorem putRecord_reads {data after : CandidateData} {hash : Hash} {kind : Kind}
    {p : Fvapi.Json.Value} {r : AnyRecordRef}
    (stored : data.putRecord hash kind p = .ok (after, r)) :
    r.kind = kind ∧ after.world.records r = some p := by
  obtain ⟨rIs, -, ⟨v, decoded⟩, observed⟩ := FvapiProof.Store.N4Spine.putRecord_held stored
  have kindIs : r.kind = kind := by
    rw [rIs]
    rfl
  refine ⟨kindIs, ?_⟩
  have same := decodeRecord_encode decoded
  have got : (Fvapi.Store.CandidateData.objects after).get? (Fvapi.Store.objectAddress
      (objectKey (.record r))) = some (encodeRecord kind p) := by
    unfold CandidateData.observe at observed
    cases found : (Fvapi.Store.CandidateData.objects after).get? (Fvapi.Store.objectAddress
        (objectKey (.record r))) with
    | none =>
      rw [found] at observed
      cases observed
    | some b =>
      rw [found] at observed
      simp only [Option.map_some, Option.getD_some, SourceRead.bytes.injEq] at observed
      rw [observed]
  have read : after.world.records r =
      (decodeRecord r.kind (encodeRecord kind p)).toOption := by
    unfold CandidateData.world
    dsimp only
    rw [got]
    rfl
  rw [read, kindIs, decoded, same]
  rfl

end RoundTrip

/-- A tree whose every node the writer holds (`NodeStored`) reads back through the candidate
world, given every leaf block is stored. -/
theorem reads_of_nodeStored {founder : String} {hash : Hash} {data : CandidateData}
    {d : Directory} (stored : FvapiProof.Store.N4Spine.NodeStored founder hash data d)
    (valid : d.Valid)
    (blocksStored : ∀ b ∈ d.flatten, blockStored data.world d.stream b = true) :
    ReadsDirectory data.world d := by
  induction stored with
  | leaf ok =>
    have reads := (putRecord_reads ok).2
    exact .leaf reads (payload_matches founder _)
      (List.all_eq_true.mpr fun b member => blocksStored b (by
        simp only [Directory.flatten]
        exact member))
  | branch ok _ ih =>
    have reads := (putRecord_reads ok).2
    cases valid with
    | branch _ _ _ _ _ childValid streams =>
      refine .branch reads (payload_matches founder _) fun child member => ?_
      have same := (streams child member).1
      refine ih child member (childValid child member) ?_
      intro b bIn
      rw [same]
      exact blocksStored b (by
        simp only [Directory.flatten]
        exact List.mem_flatMap.mpr ⟨child, member, bIn⟩)


/-- The authority the root's stored history selects: read at `head` over the root's data, it
returns the state's authority encoded under `A`. -/
def AuthorityItems (root : SealedRoot) (head : Fvapi.Json.Value) (A : AddressMap) : Prop :=
  historyItems? root.state root.data.world head .authority =
    some (root.state.authority.toList.map (eventValue A))

/-- F2 invariant: the generation at `root.reference` names the cached authority head; the
production reader returns exactly that cached head (children included: the next append rebuilds
from them) and reads back the state's authority under the root's own bindings. -/
structure AuthorityStored (root : SealedRoot) : Prop where
  selected : root.reference.kind = .generation ∧ ∃ g,
    root.data.world.records root.reference = some g ∧
      field g "authority" = headValue root.layout.authority
  head : historyHead? root.state root.data.world (headValue root.layout.authority) .authority =
    some root.layout.authority
  items : AuthorityItems root (headValue root.layout.authority) root.data.address

/-- Production `refValue` is injective (`objectRefOf` reads the reference back). -/
theorem refValue_injective {a b : AnyRecordRef} (same : refValue a = refValue b) : a = b := by
  have back := congrArg objectRefOf same
  rw [FvapiProof.Store.Formats.object_ref_value, FvapiProof.Store.Formats.object_ref_value] at back
  simpa using back

/-- The event encoder determines each root's ref: equal encodings ⇒ equal refs on every root
(members sorted stably by name keep same-name roots in order). -/
theorem eventValue_roots {A B : AddressMap} {e : Event}
    (same : eventValue A e = eventValue B e) : ∀ l ∈ e.roots, A l = B l := by
  intro l member
  let fixed : List (String × Fvapi.Json.Value) := [("operation", .int e.operation),
    ("generation", .int e.generation), ("command", .str e.command), ("caller_id", .str e.caller)]
  obtain ⟨msA, objA, -, -, filtA⟩ := FvapiProof.Json.object_law
    (fixed ++ e.roots.map fun ref => (rootMember ref, refValue (A ref)))
  obtain ⟨msB, objB, -, -, filtB⟩ := FvapiProof.Json.object_law
    (fixed ++ e.roots.map fun ref => (rootMember ref, refValue (B ref)))
  have objects : Fvapi.Json.Value.obj msA = Fvapi.Json.Value.obj msB := by
    rw [← objA, ← objB]
    exact same
  have members : msA = msB := by
    cases objects
    rfl
  have filtered := (filtA (rootMember l)).symm.trans (members ▸ filtB (rootMember l))
  rw [List.filter_append, List.filter_append] at filtered
  have rootsFiltered := List.append_cancel_left filtered
  rw [List.filter_map, List.filter_map] at rootsFiltered
  have pointwise := List.map_inj_left.mp rootsFiltered l (List.mem_filter.mpr ⟨member, by simp⟩)
  exact refValue_injective (Prod.mk.inj pointwise).2

/-- Any map the root's stored authority selects agrees with the root's bindings on every
authority root. -/
theorem authority_selected {root : SealedRoot} (stored : AuthorityStored root) {A : AddressMap}
    (selected : AuthorityItems root (headValue root.layout.authority) A) :
    ∀ l ∈ root.state.authority.flatMap Event.roots, A l = root.data.address l := by
  intro l member
  have items := stored.items
  unfold AuthorityItems at selected items
  have lists := Option.some.inj (selected.symm.trans items)
  rw [FvapiProof.Store.Hist.flatMap_eq] at member
  obtain ⟨e, eIn, lIn⟩ := List.mem_flatMap.mp member
  exact eventValue_roots ((List.map_inj_left.mp lists) e eIn) l lIn

open FvapiSpec.StoreModel in
/-- Spec bridge on the item projection (`history_items_exact`; `locals` + `headLocal` stay
visible premises). -/
theorem authorityItems_spec {root : SealedRoot} {head : Fvapi.Json.Value} {A : AddressMap}
    (locals : ∀ ref payload, root.data.world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (headLocal : Fvapi.Store.HeadLocal head) :
    AuthorityItems root head A ↔
      FvapiSpec.Store.HistoryAt (toState root.state)
        (FvapiSpec.Store.Formats.Convert.world root.data.world) head (toStream .authority)
        (root.state.authority.toList.map (eventValue A)) :=
  FvapiProof.Store.Formats.history_items_exact root.state root.data.world locals head headLocal
    .authority _

#print axioms putRecord_reads
#print axioms reads_of_nodeStored
#print axioms eventValue_roots
#print axioms authority_selected
#print axioms authorityItems_spec

end FvapiProof.Store.F2Authority
