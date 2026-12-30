import FvapiProof.Store.StartupWrapper
import FvapiProof.Store.WriterRepresent

open private Fvapi.Store.Startup.reconstruct from FvapiRef.Store.Startup

/-! O1, reader side: a root that startup opened is `Recorded`, as the writer's own roots are.
Startup's checks are the reviewed `Representation` of the opened root over its own data
(`startup_represents`); `Recorded` = the same facts in the writer's words, so the next seal
keeps them. -/
namespace FvapiProof.Store.WriterStartup

open Fvapi.Store
open FvapiProof.Store.F2Seal (headItems)
open FvapiProof.Store.F2Startup (history_ok headValue_of_read cache_world_ascend startup_authority)
open FvapiProof.Store.K2Covered (startup_opened startup_covered)
open FvapiProof.Store.SnapshotLocal (admissible_of_reached field_plain record_plain
  required_present roots_reachable)
open FvapiProof.Store.StartupSound (bind_ok guard_ok modelAddress)
open FvapiProof.Store.WriterLogical (closure_sub reach_mono rootRefs)
open FvapiProof.Store.WriterRepresent (Recorded generationRef generationRef_erase)
open FvapiProof.Store.WriterSeal (Names SoundAt)
open FvapiProof.Store.WriterStreams (StreamsStored)
open FvapiSpec.StoreModel (toLimits toState)
open FvapiSpec.Store.Formats

variable {hash : Fvapi.Store.Hash}

/-- `reconstruct`'s other three history checks (`F2Startup.reconstruct_authority` = the first):
the reader at each head value returns the head the root caches, over the replayed state's items. -/
theorem reconstruct_streams {hash : Hash} {limits : Limits} {current generation : Fvapi.Json.Value}
    {root : AnyRecordRef} {cache : ReadCache} {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache selected =
      .ok sealed) :
    (historyHead? sealed.state (cacheWorld cache) (field generation "requests") .requests =
        some sealed.layout.requests ∧
      headItems (cacheWorld cache) sealed.layout.requests =
        sealed.state.audits.toList.map fun a =>
          refValue (sealed.data.address (.audit a.ordinal))) ∧
    (historyHead? sealed.state (cacheWorld cache) (field generation "answers") .answers =
        some sealed.layout.answers ∧
      headItems (cacheWorld cache) sealed.layout.answers =
        sealed.state.answers.toList.map fun a =>
          refValue (sealed.data.address (.answer a.caller a.id))) ∧
    historyHead? sealed.state (cacheWorld cache) (field generation "changes") .changes =
        some sealed.layout.changes ∧
      headItems (cacheWorld cache) sealed.layout.changes =
        sealed.state.revisions.toList.map fun r =>
          refValue (sealed.data.address (.row r.caller r.id r.revision)) := by
  unfold Fvapi.Store.Startup.reconstruct at accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨values, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨initial, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨⟨working, data⟩, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨authority, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨requests, requestsAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨answers, answersAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨changes, changesAt, accepted⟩ := bind_ok.mp accepted
  obtain ⟨views, -, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  obtain ⟨read₁, items₁⟩ := history_ok requestsAt
  obtain ⟨read₂, items₂⟩ := history_ok answersAt
  obtain ⟨read₃, items₃⟩ := history_ok changesAt
  exact ⟨⟨read₁, by rw [items₁, FvapiProof.Store.Hist.map_eq]⟩,
    ⟨read₂, by rw [items₂, FvapiProof.Store.Hist.map_eq]⟩, read₃,
    by rw [items₃, FvapiProof.Store.Hist.map_eq]⟩

/-- A root that startup opened represents its state over its own data. -/
theorem startup_represents {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    FvapiSpec.Store.Representation (Convert.hash hash) (toLimits limits) (toState sealed.state)
      (modelAddress sealed.data.address) (Convert.world sealed.data.world)
      (generationRef sealed) := by
  obtain ⟨value, generation, cache, selected, -, -, -, visit, recon, worldIs, genAt⟩ :=
    startup_opened opened
  have refIs := generationRef_erase (startup_authority opened).selected.1
  obtain ⟨found, visited⟩ := FvapiProof.Store.Startup.visit_list_success_single _ _ _ _ _
    ((FvapiProof.Store.Traversal.visit_list_exact _ _ _ _ _ _).mp visit)
  change FvapiSpec.Store.Visit _ _ [] (.record (Convert.record sealed.reference)) _ _ at visited
  rw [← refIs] at visited
  obtain ⟨payload, rfl⟩ := FvapiProof.Store.Startup.visit_record_value _ _ _ _ _ _ visited
  have payloadAt := FvapiProof.Store.Startup.visited_record_payload _ _ _ _ _ _ visited
  rw [refIs, FvapiProof.Store.Formats.cache_roundtrip_prod,
    FvapiProof.Store.Formats.record_roundtrip_prod, ← worldIs, genAt] at payloadAt
  cases payloadAt
  have represented := FvapiProof.Store.StartupViews.reconstruct_represents (Convert.hash hash)
    (toLimits limits) _ value generation (generationRef sealed) (Convert.cache cache)
    (selected.map Convert.key) sealed visited (by
      rw [refIs]
      simpa [Function.comp_def] using recon)
  rw [FvapiProof.Store.Formats.cache_roundtrip_prod, ← worldIs] at represented
  exact represented

/-- A history head the generation stores is the encoding of the head read at it. -/
theorem stored_head {s : State} {w : World} {g : Fvapi.Json.Value} {st : Stream} {h : Head}
    {name : String} (shape : FvapiSpec.Store.PayloadAdmissible .generation g)
    (ordered : FvapiSpec.Json.keysAscend g = true)
    (included : (name, true, FvapiSpec.Store.headSchema) ∈
      (match FvapiSpec.Store.payloadSchema .generation with | .record fields => fields | _ => []))
    (read : historyHead? s w (field g name) st = some h) : field g name = headValue h := by
  obtain ⟨child, found, childShape⟩ := required_present shape.1 included
  have childOrdered := FvapiProof.Store.Startup.member_keys_ascend g child name ordered found
  have fieldIs : field g name = child := by
    simp only [field, ← FvapiProof.Store.Formats.member_equal, found, Option.getD_some]
  rw [fieldIs] at read ⊢
  exact (headValue_of_read childShape childOrdered read).symm

/-- The generation's views are records without a digest: nothing below them is a reference. -/
theorem views_plain {g : Fvapi.Json.Value}
    (shape : FvapiSpec.Store.PayloadAdmissible .generation g) :
    objectRefOf (field g "views") = none ∧
      ∀ kind, objectRefOf (field (field g "views") (indexName kind)) = none := by
  have back : ∀ {v : Fvapi.Json.Value}, FvapiSpec.Store.objectRefOf v = none →
      objectRefOf v = none := by
    intro v plain
    rw [← FvapiProof.Store.Formats.object_ref_of] at plain
    simpa using plain
  obtain ⟨views, viewsAt, viewsShape⟩ := required_present (name := "views") shape.1
    (List.mem_of_getElem? (i := 14) rfl)
  have viewsField : field g "views" = views := by
    simp only [field, ← FvapiProof.Store.Formats.member_equal, viewsAt, Option.getD_some]
  rw [viewsField]
  refine ⟨back (record_plain viewsShape (by decide)), fun kind => back ?_⟩
  have named : indexName kind ∈ FvapiSpec.Store.indexNames := by cases kind <;> decide
  rw [← FvapiProof.Store.Formats.field_equal]
  exact field_plain viewsShape
    (List.mem_map_of_mem (f := fun n => FvapiSpec.Store.required n FvapiSpec.Store.viewSchema)
      named) (by decide)

/-- Every root that startup opens is recorded as the writer's own roots are. -/
theorem startup_recorded {limits : Limits} {current : Bytes} {objects : ObjectObservations}
    {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) : Recorded
      hash sealed := by
  have represented := startup_represents opened
  have rootsReach := roots_reachable represented
  have kindIs := (startup_authority opened).selected.1
  have refIs := generationRef_erase kindIs
  obtain ⟨value, generation, cache, selected, -, -, -, -, recon, worldIs, genAt⟩ :=
    startup_opened opened
  obtain ⟨-, committed, replayed, -, closure, meaning, cross, g, found, callers, caller, store,
    number, operation, request, answer, change, catalog, -, -, -, -, -⟩ := represented
  have top : FvapiSpec.Store.Reachable (Convert.world sealed.data.world)
      [.record (generationRef sealed).erase] (.record (generationRef sealed).erase) :=
    .root (List.mem_singleton_self _)
  have shape : FvapiSpec.Store.PayloadAdmissible .generation g :=
    admissible_of_reached closure top found
  have same : g = generation := by
    rw [refIs] at found
    have back : sealed.data.world.records sealed.reference = some g := by
      simpa [Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod] using found
    exact Option.some.inj (back.symm.trans genAt)
  subst same
  have ordered := cache_world_ascend cache sealed.reference g (by rw [← worldIs]; exact genAt)
  obtain ⟨⟨read₁, items₁⟩, ⟨read₂, items₂⟩, read₃, items₃⟩ := reconstruct_streams recon
  obtain ⟨read₀, -⟩ := FvapiProof.Store.F2Startup.reconstruct_authority recon
  rw [← worldIs] at read₀ read₁ read₂ read₃ items₁ items₂ items₃
  have head₀ := stored_head shape ordered (List.mem_of_getElem? (i := 10) rfl) read₀
  have head₁ := stored_head shape ordered (List.mem_of_getElem? (i := 11) rfl) read₁
  have head₂ := stored_head shape ordered (List.mem_of_getElem? (i := 12) rfl) read₂
  have head₃ := stored_head shape ordered (List.mem_of_getElem? (i := 13) rfl) read₃
  rw [head₁] at read₁
  rw [head₂] at read₂
  rw [head₃] at read₃
  have below : ∀ r ∈ rootRefs (toState sealed.state) (modelAddress sealed.data.address),
      FvapiSpec.Store.Reachable (Convert.world sealed.data.world)
        [.record (generationRef sealed).erase] r := by
    intro r inside
    obtain ⟨logical, member, rfl⟩ := List.mem_map.mp inside
    exact rootsReach logical member
  have owned : ∀ ref, FvapiSpec.Store.Reachable (Convert.world sealed.data.world)
      [.record (generationRef sealed).erase] (.record ref) →
      FvapiSpec.Store.StructuralKind ref.kind → ∀ p,
        (Convert.world sealed.data.world).records ref = some p →
          FvapiSpec.Store.textAt p "caller_id" = (toState sealed.state).founder :=
    fun ref reached structural p here => (callers ref reached structural p here).trans caller
  simp only [FvapiProof.Store.Formats.text_equal, FvapiProof.Store.Formats.number_equal]
    at caller store number operation request answer change catalog
  obtain ⟨viewsPlain, viewPlain⟩ := views_plain shape
  refine ⟨⟨committed, replayed, ⟨closure_sub closure below, meaning,
      fun ref reached => cross ref (reach_mono below reached),
      fun ref reached => owned ref (reach_mono below reached)⟩,
      FvapiProof.Store.StartupCongruence.replay_admitted replayed⟩,
    ⟨⟨read₁, items₁⟩, ⟨read₂, items₂⟩, ⟨read₃, items₃⟩⟩,
    ⟨kindIs, g, genAt, ⟨caller, store, number, operation, request, answer, change, catalog, head₀,
      head₁, head₂, head₃, viewsPlain, viewPlain, fun kind => ?_⟩⟩, ?_⟩
  · obtain ⟨⟨g', genAt', decodes⟩, -⟩ := startup_covered opened kind
    rw [genAt] at genAt'
    cases genAt'
    exact decodes
  · intro ref reached p here
    change FvapiSpec.Store.Reachable _ [.record (Convert.record sealed.reference)] _ at reached
    rw [← refIs] at reached
    exact ⟨cross ref reached p here, fun structural => owned ref reached structural p here⟩

#print axioms startup_represents
#print axioms startup_recorded

end FvapiProof.Store.WriterStartup
