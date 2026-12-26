import FvapiProof.Store.TraversalComplete
import FvapiProof.Store.Formats.FullChecks

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json
open FvapiProof.Store.Traversal

def cacheObserved (cache : Fvapi.Store.ReadCache) : ObjectObservations :=
  fun key => Convert.source (Fvapi.Store.cacheSource cache (Convert.keyBack key))

theorem cache_source_world (cache : Fvapi.Store.ReadCache) :
    SourceWorld (cacheObserved cache) (Convert.world (Fvapi.Store.cacheWorld cache)) := by
  constructor
  · intro reference
    simp only [Convert.world, Fvapi.Store.cacheWorld, key_back_of_object, cacheObserved,
      Fvapi.Store.cacheSource]
    cases Fvapi.Store.cached cache (Convert.keyBack (objectKey reference)) <;> rfl
  · intro reference payload
    rw [(cache_world_exact cache).2 reference payload]
    constructor
    · rintro ⟨bytes, present, outcome⟩
      exact ⟨bytes, present, (envelope_success_exact reference.kind payload bytes).mp outcome⟩
    · rintro ⟨bytes, present, encoding⟩
      exact ⟨bytes, present, (envelope_success_exact reference.kind payload bytes).mpr encoding⟩

theorem cached_visit_trace (hash : Fvapi.Store.Hash) (cache : Fvapi.Store.ReadCache)
    (roots : List Fvapi.Store.ObjectRef) (final : Fvapi.Store.ReadCache)
    (reads : List Fvapi.Store.ObjectKey)
    (accepted : Fvapi.Store.visitList hash (Fvapi.Store.cacheSource cache) [] roots = (.ok
      final, reads)) :
    VisitList (Convert.hash hash) (cacheObserved cache) [] (roots.map Convert.object)
      (.ok (Convert.cache final)) (reads.map Convert.key) := by
  unfold cacheObserved
  simpa only [Convert.cache, List.map_nil, Except.map, Except.mapError] using
    (visit_list_exact hash (Fvapi.Store.cacheSource cache) [] roots (.ok final) reads).mp accepted

theorem cached_visit_closed (hash : Fvapi.Store.Hash) (cache : Fvapi.Store.ReadCache)
    (roots : List Fvapi.Store.ObjectRef) (final : Fvapi.Store.ReadCache)
    (accepted : (Fvapi.Store.visitList hash (Fvapi.Store.cacheSource cache) [] roots).1 = .ok
      final) :
    ∃ rank bound, ClosedCache (Convert.hash hash) (cacheObserved cache)
      (Convert.world (Fvapi.Store.cacheWorld cache)) (roots.map Convert.object)
      (Convert.cache final) rank bound ∧
      ∀ reference ∈ roots.map Convert.object,
        Stored (Convert.hash hash) (Convert.world (Fvapi.Store.cacheWorld cache)) reference ∧
          Black (Convert.cache final) (objectKey reference) := by
  have trace := cached_visit_trace hash cache roots final _ (Prod.ext accepted rfl)
  exact visit_list_closed (Convert.hash hash) (cacheObserved cache) _ (cache_source_world cache)
    (roots.map Convert.object) [] (fun _ => 0) 0 (closed_cache_empty _ _ _ _) _
    (fun reference member => Reachable.root member) _ _ trace

theorem cached_success_closure (hash : Fvapi.Store.Hash) (cache : Fvapi.Store.ReadCache)
    (roots : List Fvapi.Store.ObjectRef) (final : Fvapi.Store.ReadCache)
    (accepted : (Fvapi.Store.visitList hash (Fvapi.Store.cacheSource cache) [] roots).1 = .ok
      final) :
    ClosureValid (Convert.hash hash) (Convert.world (Fvapi.Store.cacheWorld cache))
      (roots.map Convert.object) := by
  exact success_closure (Convert.hash hash) (cacheObserved cache) _ (cache_source_world cache) _ _ _
    (cached_visit_trace hash cache roots final _ (Prod.ext accepted rfl))

theorem cached_closure_no_error (hash : Fvapi.Store.Hash) (cache : Fvapi.Store.ReadCache)
    (roots : List Fvapi.Store.ObjectRef)
    (closed : ClosureValid (Convert.hash hash) (Convert.world (Fvapi.Store.cacheWorld cache))
      (roots.map Convert.object))
    (error : Fvapi.Store.ReadError)
    (refused : (Fvapi.Store.visitList hash (Fvapi.Store.cacheSource cache) [] roots).1 =
      .error error) :
    False := by
  have trace := (visit_list_exact hash (Fvapi.Store.cacheSource cache) [] roots (.error error) _).mp
    (Prod.ext refused rfl)
  apply no_closure_error (Convert.hash hash) (cacheObserved cache) _ (cache_source_world cache)
    _ closed (Convert.error error) _
  unfold cacheObserved
  simpa only [Convert.cache, List.map_nil, Except.map, Except.mapError] using trace

theorem record_header_kind (kind : Fvapi.Store.Kind) (payload : Value) (bytes : Bytes)
    (encoding : RecordEncoding (Convert.kind kind) payload bytes) :
    ∃ header, Fvapi.Json.decode (fromBytes bytes) = .ok header ∧
      Fvapi.Store.kindOfName (Fvapi.Store.textAt header "kind") = some kind := by
  obtain ⟨header, generic, supported, _, _⟩ := encoding
  refine ⟨header, (generic_decoded generic).1, ?_⟩
  have mapped : (Fvapi.Store.kindOfName (Fvapi.Store.textAt header "kind")).map Convert.kind =
      some (Convert.kind kind) := by
    simpa only [kind_of_name, text_equal] using supported.2.1
  cases found : Fvapi.Store.kindOfName (Fvapi.Store.textAt header "kind") with
  | none => simp [found] at mapped
  | some actual =>
    simp only [found, Option.map_some, Option.some.injEq] at mapped
    have same := congrArg Convert.kindBack mapped
    simp only [kind_roundtrip_prod] at same
    cases same
    rfl

theorem record_cross_payload (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State)
    (world : Fvapi.Store.World) (entry : Fvapi.Store.CacheEntry) (kind : Fvapi.Store.Kind)
    (payload : Value) (space : entry.key.space = .record)
    (encoding : RecordEncoding (Convert.kind kind) payload (toBytes entry.bytes)) :
    Fvapi.Store.recordCrossValid hash state world entry =
      Fvapi.Store.crossRecord hash state world kind payload := by
  have envelope :=
    (envelope_success_exact (Convert.kind kind) payload (toBytes entry.bytes)).mpr encoding
  have mapped := (decode_record_exact kind (toBytes entry.bytes) (.ok payload)).mpr envelope
  rw [FvapiSpec.StoreModel.bytesRoundTrip] at mapped
  have decoded : Fvapi.Store.decodeRecord kind entry.bytes = .ok payload := by
    cases found : Fvapi.Store.decodeRecord kind entry.bytes with
    | error error => simp [found, Except.mapError] at mapped
    | ok actual =>
      simp only [found, Except.mapError, Except.ok.injEq] at mapped
      cases mapped
      rfl
  obtain ⟨header, json, kindAt⟩ := record_header_kind kind payload (toBytes entry.bytes) encoding
  rw [FvapiSpec.StoreModel.bytesRoundTrip] at json
  simp only [Fvapi.Store.recordCrossValid, space, json, kindAt, decoded]

theorem record_key_space (entry : Fvapi.Store.CacheEntry) (reference : AnyRecordRef)
    (same : objectKey (.record reference) = Convert.key entry.key) : entry.key.space = .record := by
  have space := congrArg ObjectKey.space same
  cases selected : entry.key.space <;>
    simp_all only [objectKey, Convert.key, Convert.space, ObjectKey.mk.injEq, reduceCtorEq]

theorem blob_key_space (entry : Fvapi.Store.CacheEntry) (reference : BlobRef)
    (same : objectKey (.blob reference) = Convert.key entry.key) : entry.key.space = .blob := by
  have space := congrArg ObjectKey.space same
  cases selected : entry.key.space <;>
    simp_all only [objectKey, Convert.key, Convert.space, ObjectKey.mk.injEq, reduceCtorEq]

theorem record_entry_view (hash : Fvapi.Store.Hash) (cache : Fvapi.Store.ReadCache)
    (entry : Fvapi.Store.CacheEntry) (reference : AnyRecordRef) (payload : Value)
    (stored : Stored (Convert.hash hash) (Convert.world (Fvapi.Store.cacheWorld cache))
      (.record reference))
    (found : (Convert.world (Fvapi.Store.cacheWorld cache)).records reference = some payload)
    (key : objectKey (.record reference) = Convert.key entry.key)
    (source : cacheObserved cache (Convert.key entry.key) = .bytes (toBytes entry.bytes)) :
    RecordEncoding reference.kind payload (toBytes entry.bytes) ∧
      Fvapi.Store.AnyRecordRef.mk (Convert.kindBack reference.kind) entry.key.digest
        entry.bytes.size = Convert.recordBack reference := by
  obtain ⟨_, bytes, present, length, _, actual, actualAt, encoding⟩ := stored
  have samePayload := Option.some.inj (actualAt.symm.trans found)
  cases samePayload
  have bytesAt := (cache_source_world cache).bytes (.record reference)
  rw [key, source, present] at bytesAt
  have sameBytes := Option.some.inj bytesAt
  rw [sameBytes] at encoding length
  have digest := congrArg Convert.digestBack (congrArg ObjectKey.digest key)
  simp only [objectKey, Convert.key, digest_roundtrip_prod] at digest
  exact ⟨encoding, by
    simp only [Convert.recordBack, Fvapi.Store.AnyRecordRef.mk.injEq]
    exact ⟨True.intro, digest.symm, (FvapiProof.Bytes.size_toList _).trans length⟩⟩

theorem record_entry_check_exact (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State)
    (cache : Fvapi.Store.ReadCache) (entry : Fvapi.Store.CacheEntry)
    (reference : AnyRecordRef) (payload : Value)
    (stored : Stored (Convert.hash hash) (Convert.world (Fvapi.Store.cacheWorld cache))
      (.record reference))
    (found : (Convert.world (Fvapi.Store.cacheWorld cache)).records reference = some payload)
    (key : objectKey (.record reference) = Convert.key entry.key)
    (source : cacheObserved cache (Convert.key entry.key) = .bytes (toBytes entry.bytes)) :
    Fvapi.Store.recordCrossValid hash state (Fvapi.Store.cacheWorld cache) entry = true ↔
      CrossRecord (Convert.hash hash) (toState state) (Convert.world (Fvapi.Store.cacheWorld cache))
        reference.kind payload := by
  obtain ⟨encoding, _⟩ :=
    record_entry_view hash cache entry reference payload stored found key source
  have encoded : RecordEncoding (Convert.kind (Convert.kindBack reference.kind)) payload
      (toBytes entry.bytes) := by simpa only [kind_forward] using encoding
  rw [record_cross_payload hash state _ entry (Convert.kindBack reference.kind) payload
    (record_key_space entry reference key) encoded]
  have valid := cache_world_payload_valid cache (Convert.recordBack reference) payload found
  simpa only [kind_forward] using cross_record_exact hash state (Fvapi.Store.cacheWorld cache)
    (cache_world_payload_valid cache) (Convert.kindBack reference.kind) payload valid

theorem selected_records (hash : Fvapi.Store.Hash) (cache : Fvapi.Store.ReadCache)
    (roots : List Fvapi.Store.ObjectRef) (final : Fvapi.Store.ReadCache)
    (accepted : (Fvapi.Store.visitList hash (Fvapi.Store.cacheSource cache) [] roots).1 = .ok final)
    (check : Fvapi.Store.CacheEntry → Bool) (predicate : AnyRecordRef → Value → Prop)
    (blob : ∀ entry reference, objectKey (.blob reference) = Convert.key entry.key →
      check entry = true)
    (record : ∀ entry reference payload,
      Stored (Convert.hash hash) (Convert.world (Fvapi.Store.cacheWorld cache))
        (.record reference) →
      (Convert.world (Fvapi.Store.cacheWorld cache)).records reference = some payload →
      objectKey (.record reference) = Convert.key entry.key →
      cacheObserved cache (Convert.key entry.key) = .bytes (toBytes entry.bytes) →
      (check entry = true ↔ predicate reference payload)) :
    final.all check = true ↔
      ∀ reference, Reachable (Convert.world (Fvapi.Store.cacheWorld cache))
          (roots.map Convert.object) (.record reference) →
        ∀ payload, (Convert.world (Fvapi.Store.cacheWorld cache)).records reference = some payload →
          predicate reference payload := by
  obtain ⟨rank, bound, good, selected⟩ := cached_visit_closed hash cache roots final accepted
  constructor
  · intro checks reference reachable payload found
    obtain ⟨stored, entry, entryAt, black⟩ := closed_reachable (Convert.hash hash)
      (cacheObserved cache) _ _ (Convert.cache final) rank bound good selected (.record reference)
      reachable
    have member := cached_member (Convert.cache final) (objectKey (.record reference)) entry entryAt
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    have key := (cached_some_key (Convert.cache final) (objectKey (.record reference))
      (Convert.cacheEntry original) entryAt).symm
    have source := good.aligned (Convert.cacheEntry original)
      (List.mem_map.mpr ⟨original, present, rfl⟩)
    exact (record original reference payload stored found key source).mp
      (List.all_eq_true.mp checks original present)
  · intro checks
    apply List.all_eq_true.mpr
    intro entry member
    have present : Convert.cacheEntry entry ∈ Convert.cache final :=
      List.mem_map.mpr ⟨entry, member, rfl⟩
    obtain ⟨reference, stored, reachable, key⟩ := good.rooted (Convert.cacheEntry entry) present
    have source := good.aligned (Convert.cacheEntry entry) present
    cases reference with
    | blob reference => exact blob entry reference key
    | record reference =>
      obtain ⟨valid, bytes, bytesAt, length, digest, payload, found, encoding⟩ := stored
      have stored : Stored (Convert.hash hash) (Convert.world (Fvapi.Store.cacheWorld cache))
          (.record reference) := ⟨valid, bytes, bytesAt, length, digest, payload, found, encoding⟩
      exact (record entry reference payload stored found key source).mpr
        (checks reference reachable payload found)

theorem selected_cross_records (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State)
    (cache : Fvapi.Store.ReadCache) (roots : List Fvapi.Store.ObjectRef)
    (final : Fvapi.Store.ReadCache)
    (accepted : (Fvapi.Store.visitList hash (Fvapi.Store.cacheSource cache) [] roots).1 = .ok
      final) :
    final.all (Fvapi.Store.recordCrossValid hash state (Fvapi.Store.cacheWorld cache)) = true ↔
      ∀ reference, Reachable (Convert.world (Fvapi.Store.cacheWorld cache))
          (roots.map Convert.object) (.record reference) →
        ∀ payload, (Convert.world (Fvapi.Store.cacheWorld cache)).records reference = some payload →
          CrossRecord (Convert.hash hash) (toState state)
            (Convert.world (Fvapi.Store.cacheWorld cache)) reference.kind payload := by
  apply selected_records hash cache roots final accepted
    (Fvapi.Store.recordCrossValid hash state (Fvapi.Store.cacheWorld cache))
    (fun reference payload => CrossRecord (Convert.hash hash) (toState state)
      (Convert.world (Fvapi.Store.cacheWorld cache)) reference.kind payload)
  · intro entry reference key
    simp only [Fvapi.Store.recordCrossValid, blob_key_space entry reference key]
  · exact record_entry_check_exact hash state cache

theorem structural_kind_exact (kind : Fvapi.Store.Kind) :
    Fvapi.Store.structuralKind kind = true ↔ StructuralKind (Convert.kind kind) := by
  cases kind <;> unfold StructuralKind <;> decide

theorem record_entry_caller_exact (hash : Fvapi.Store.Hash) (cache : Fvapi.Store.ReadCache)
    (founder : String) (entry : Fvapi.Store.CacheEntry) (reference : AnyRecordRef) (payload : Value)
    (stored : Stored (Convert.hash hash) (Convert.world (Fvapi.Store.cacheWorld cache))
      (.record reference))
    (found : (Convert.world (Fvapi.Store.cacheWorld cache)).records reference = some payload)
    (key : objectKey (.record reference) = Convert.key entry.key)
    (source : cacheObserved cache (Convert.key entry.key) = .bytes (toBytes entry.bytes)) :
    Fvapi.Store.structuralCallerMatches (Fvapi.Store.cacheWorld cache) founder entry = true ↔
      (StructuralKind reference.kind → textAt payload "caller_id" = founder) := by
  obtain ⟨encoding, reconstructed⟩ :=
    record_entry_view hash cache entry reference payload stored found key source
  obtain ⟨header, json, kindAt⟩ := record_header_kind (Convert.kindBack reference.kind) payload
    (toBytes entry.bytes) (by simpa only [kind_forward] using encoding)
  rw [FvapiSpec.StoreModel.bytesRoundTrip] at json
  have structural : Fvapi.Store.structuralKind (Convert.kindBack reference.kind) = true ↔
      StructuralKind reference.kind := by
    simpa only [kind_forward] using structural_kind_exact (Convert.kindBack reference.kind)
  simp only [Fvapi.Store.structuralCallerMatches, record_key_space entry reference key, json,
    kindAt]
  by_cases valid : StructuralKind reference.kind
  · rw [structural.mpr valid]
    change (Fvapi.Store.cacheWorld cache).records (Convert.recordBack reference) =
      some payload at found
    simp only [↓reduceIte, reconstructed, found, Option.any_some, beq_iff_eq, text_equal,
      valid, true_implies]
  · have rejected : Fvapi.Store.structuralKind (Convert.kindBack reference.kind) = false := by
      exact Bool.eq_false_iff.mpr (fun accepted => valid (structural.mp accepted))
    simp only [rejected, Bool.false_eq_true, ↓reduceIte, valid, false_implies]

theorem selected_structural_callers (hash : Fvapi.Store.Hash) (cache : Fvapi.Store.ReadCache)
    (founder : String) (roots : List Fvapi.Store.ObjectRef) (final : Fvapi.Store.ReadCache)
    (accepted : (Fvapi.Store.visitList hash (Fvapi.Store.cacheSource cache) [] roots).1 = .ok
      final) :
    final.all (Fvapi.Store.structuralCallerMatches (Fvapi.Store.cacheWorld cache) founder) = true ↔
      StructuralCallerExact founder (Convert.world (Fvapi.Store.cacheWorld cache))
        (roots.map Convert.object) := by
  rw [StructuralCallerExact]
  have exactCheck := selected_records hash cache roots final accepted
    (Fvapi.Store.structuralCallerMatches (Fvapi.Store.cacheWorld cache) founder)
    (fun reference payload => StructuralKind reference.kind → textAt payload "caller_id" = founder)
    (by
      intro entry reference key
      simp only [Fvapi.Store.structuralCallerMatches, blob_key_space entry reference key])
    (record_entry_caller_exact hash cache founder)
  refine exactCheck.trans ⟨?_, ?_⟩
  · intro checks reference reachable structural payload found
    exact checks reference reachable payload found structural
  · intro checks reference reachable payload found structural
    exact checks reference reachable structural payload found

#print axioms selected_structural_callers
#print axioms selected_records
#print axioms record_entry_view
#print axioms selected_cross_records
#print axioms cached_success_closure
#print axioms cached_closure_no_error
#print axioms record_cross_payload

end FvapiProof.Store.Formats
