import FvapiProof.Store.StartupCandidates
import FvapiProof.Store.Formats.TraversalClosure
import FvapiRef.Store.Startup

open private Fvapi.Store.objectAddress Fvapi.Store.insertObject Fvapi.Store.CandidateData.logical
  from Fvapi.Store.Candidates

/-! S3 C1: `retainCache` succeeds on a cache whose entries pass its per-entry checks with
same-key entries agreeing on bytes, and binds no logical name (bindings come from replay). -/
namespace FvapiProof.Store.StartupRetain

open Fvapi.Store Fvapi.Json

theorem foldlM_invariant {α β ε : Type} (f : β → α → Except ε β) (P : β → Prop) (Q : α → Prop)
    (step : ∀ b a, P b → Q a → ∃ b', f b a = .ok b' ∧ P b') :
    ∀ (items : List α) (init : β), P init → (∀ a ∈ items, Q a) →
      ∃ final, items.foldlM f init = .ok final ∧ P final
  | [], init, holds, _ => ⟨init, rfl, holds⟩
  | a :: rest, init, holds, each => by
    obtain ⟨next, stepped, nextHolds⟩ := step init a holds (each a (by simp))
    obtain ⟨final, folded, finalHolds⟩ := foldlM_invariant f P Q step rest next nextHolds
      (fun b member => each b (List.mem_cons_of_mem _ member))
    refine ⟨final, ?_, finalHolds⟩
    rw [List.foldlM_cons, stepped]
    exact folded

theorem foldlM_ok {α β ε : Type} (f : β → α → Except ε β) (P R : β → Prop) (Q : α → Prop)
    (weaken : ∀ b, P b → R b) (step : ∀ b a, P b → Q a → ∃ b', f b a = .ok b' ∧ P b')
    (items : List α) (init : β) (holds : P init) (each : ∀ a ∈ items, Q a) :
    ∃ final, items.foldlM f init = .ok final ∧ R final := by
  obtain ⟨final, folded, held⟩ := foldlM_invariant f P Q step items init holds each
  exact ⟨final, folded, weaken final held⟩

theorem insert_object_ok (before : CandidateData) (reference : ObjectRef) (bytes : Bytes)
    (agree : ∀ existing, before.observe (objectKey reference) = .bytes existing →
      existing = bytes) :
    ∃ after, Fvapi.Store.insertObject before reference bytes = .ok after ∧
      Fvapi.Store.CandidateData.logical after = Fvapi.Store.CandidateData.logical before := by
  unfold Fvapi.Store.insertObject
  dsimp only
  split
  next existing found =>
    have same := agree existing (by
      rw [Std.ExtTreeMap.get?_eq_getElem?] at found
      unfold CandidateData.observe
      simp [found])
    exact ⟨before, by simp [same], rfl⟩
  next missing => exact ⟨_, rfl, rfl⟩

theorem put_blob_ok (before : CandidateData) (hash : Hash) (bytes : Bytes)
    (valid : (⟨hash bytes, bytes.size⟩ : BlobRef).Valid)
    (agree : ∀ existing,
      before.observe (objectKey (.blob ⟨hash bytes, bytes.size⟩)) = .bytes existing →
        existing = bytes) :
    ∃ after, before.putBlob hash bytes = .ok (after, ⟨hash bytes, bytes.size⟩) ∧
      Fvapi.Store.CandidateData.logical after = Fvapi.Store.CandidateData.logical before := by
  obtain ⟨after, inserted, kept⟩ :=
    insert_object_ok before (.blob ⟨hash bytes, bytes.size⟩) bytes agree
  refine ⟨after, ?_, kept⟩
  unfold CandidateData.putBlob
  dsimp only
  split
  next invalid => exact absurd valid invalid
  next =>
    change (Fvapi.Store.insertObject before (.blob ⟨hash bytes, bytes.size⟩) bytes).map
      (fun result => (result, (⟨hash bytes, bytes.size⟩ : BlobRef))) = _
    rw [inserted]
    rfl

theorem put_record_ok (before : CandidateData) (hash : Hash) (kind : Kind) (payload : Value)
    (bytes : Bytes) (encoded : encodeRecord kind payload = bytes)
    (decoded : ∃ value, decodeRecord kind bytes = .ok value)
    (valid : (⟨kind, hash bytes, bytes.size⟩ : AnyRecordRef).Valid)
    (agree : ∀ existing,
      before.observe (objectKey (.record ⟨kind, hash bytes, bytes.size⟩)) = .bytes existing →
        existing = bytes) :
    ∃ after, before.putRecord hash kind payload = .ok (after, ⟨kind, hash bytes, bytes.size⟩) ∧
      Fvapi.Store.CandidateData.logical after = Fvapi.Store.CandidateData.logical before := by
  subst encoded
  obtain ⟨value, decodedAt⟩ := decoded
  obtain ⟨after, inserted, kept⟩ := insert_object_ok before
    (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).size⟩)
    (encodeRecord kind payload) agree
  refine ⟨after, ?_, kept⟩
  unfold CandidateData.putRecord
  dsimp only
  rw [BuiltRecord.decodeBuilt_eq]
  split
  next invalid => exact absurd valid invalid
  next =>
    change Except.bind (decodeRecord kind (encodeRecord kind payload)) (fun _ =>
      (Fvapi.Store.insertObject before
        (.record ⟨kind, hash (encodeRecord kind payload), (encodeRecord kind payload).size⟩)
        (encodeRecord kind payload)).map (fun result =>
          (result, (⟨kind, hash (encodeRecord kind payload),
            (encodeRecord kind payload).size⟩ : AnyRecordRef)))) = _
    rw [decodedAt]
    simp only [Except.bind]
    rw [inserted]
    rfl

/-- retainCache's per-entry checks, over the entry alone. -/
def Retainable (hash : Hash) (entry : CacheEntry) : Prop :=
  match entry.key.space with
  | .blob => (⟨hash entry.bytes, entry.bytes.size⟩ : BlobRef).Valid ∧
      objectKey (.blob ⟨hash entry.bytes, entry.bytes.size⟩) = entry.key
  | .record => ∃ members kind value,
      Fvapi.Json.decode entry.bytes = .ok (.obj members) ∧
      kindOfName (textAt (.obj members) "kind") = some kind ∧
      encodeRecord kind (field (.obj members) "payload") = entry.bytes ∧
      decodeRecord kind entry.bytes = .ok value ∧
      (⟨kind, hash entry.bytes, entry.bytes.size⟩ : AnyRecordRef).Valid ∧
      objectKey (.record ⟨kind, hash entry.bytes, entry.bytes.size⟩) = entry.key

/-- Same key ⇒ same bytes (a Visit cache reads every key from one observation function). -/
def Coherent (cache : ReadCache) : Prop :=
  ∀ first ∈ cache, ∀ second ∈ cache, first.key = second.key → first.bytes = second.bytes

private def Retained (cache : ReadCache) (data : CandidateData) : Prop :=
  (∀ key existing, data.observe key = .bytes existing →
    ∃ entry ∈ cache, entry.key = key ∧ entry.bytes = existing) ∧
  Fvapi.Store.CandidateData.logical data = {}

private theorem retained_agree {cache : ReadCache} {data : CandidateData} {entry : CacheEntry}
    (coherent : Coherent cache) (retained : Retained cache data) (member : entry ∈ cache)
    (existing : Bytes) (observed : data.observe entry.key = .bytes existing) :
    existing = entry.bytes := by
  obtain ⟨other, otherMember, otherKey, otherBytes⟩ := retained.1 _ existing observed
  rw [← otherBytes]
  exact coherent other otherMember entry member otherKey

private theorem retained_insert {cache : ReadCache} {before after : CandidateData}
    {entry : CacheEntry} (retained : Retained cache before) (member : entry ∈ cache)
    (observe : ∀ key, after.observe key =
      if key = entry.key then .bytes entry.bytes else before.observe key)
    (kept : Fvapi.Store.CandidateData.logical after =
      Fvapi.Store.CandidateData.logical before) :
    Retained cache after := by
  refine ⟨fun key existing observed => ?_, kept.trans retained.2⟩
  rw [observe key] at observed
  by_cases same : key = entry.key
  · simp only [same, reduceIte, SourceRead.bytes.injEq] at observed
    exact ⟨entry, member, same.symm, observed⟩
  · simp only [same, reduceIte] at observed
    exact retained.1 key existing observed

theorem retain_cache_ok (hash : Hash) (cache : ReadCache)
    (retainable : ∀ entry ∈ cache, Retainable hash entry) (coherent : Coherent cache) :
    ∃ data, Fvapi.Store.Startup.retainCache hash cache = .ok data ∧
      Fvapi.Store.CandidateData.logical data = {} := by
  unfold Fvapi.Store.Startup.retainCache
  have start : Retained cache {} := by
    refine ⟨fun key existing observed => ?_, rfl⟩
    simp [CandidateData.observe] at observed
  refine foldlM_ok _ (Retained cache)
    (fun data => Fvapi.Store.CandidateData.logical data = {})
    (fun entry => entry ∈ cache ∧ Retainable hash entry) (fun _ held => held.2) ?_ cache {} start
    (fun entry member => ⟨member, retainable entry member⟩)
  intro before entry retained ⟨member, checks⟩
  unfold Retainable at checks
  unfold Fvapi.Store.Startup.retainEntry
  cases space : entry.key.space with
  | blob =>
    simp only [space] at checks
    obtain ⟨valid, key⟩ := checks
    obtain ⟨after, stored, kept⟩ := put_blob_ok before hash entry.bytes valid
      (fun existing observed => retained_agree coherent retained member existing
        (key ▸ observed))
    refine ⟨after, ?_, ?_⟩
    · simp only [stored, bind, Except.bind, key, reduceIte, pure, Except.pure]
    · have observe : ∀ key', after.observe key' =
          if key' = entry.key then .bytes entry.bytes else before.observe key' := by
        intro key'
        rw [(FvapiProof.Store.Startup.put_blob_observe before after hash entry.bytes _ stored
          key').2, key]
      exact retained_insert retained member observe kept
  | record =>
    simp only [space] at checks
    obtain ⟨members, kind, value, decoded, kinded, encoded, decodedRecord, valid, key⟩ := checks
    obtain ⟨after, stored, kept⟩ := put_record_ok before hash kind (field (.obj members) "payload")
      entry.bytes encoded ⟨value, decodedRecord⟩ valid
      (fun existing observed => retained_agree coherent retained member existing
        (key ▸ observed))
    refine ⟨after, ?_, ?_⟩
    · simp only [decoded, kinded, stored, bind, Except.bind, key, reduceIte, pure, Except.pure]
    · have observe : ∀ key', after.observe key' =
          if key' = entry.key then .bytes entry.bytes else before.observe key' := by
        intro key'
        have law := FvapiProof.Store.Startup.put_record_observe before after hash kind
          (field (.obj members) "payload") _ stored key'
        dsimp only at law
        rw [law.2, key, encoded]
      exact retained_insert retained member observe kept

#print axioms retain_cache_ok

/-! Visit bridge: every entry of a successful startup Visit cache was read from the observation
function and accepted, so the converted cache is retainable + coherent. -/

open FvapiSpec.Store.Formats in
/-- Every entry of a Visit cache = an accepted read of its key from `observed`. -/
def ReadEntries (hash : FvapiSpec.Store.Hash) (observed : FvapiSpec.Store.ObjectObservations)
    (cache : FvapiSpec.Store.ReadCache) : Prop :=
  ∀ entry ∈ cache, observed entry.key = .bytes entry.bytes ∧
    ∃ reference value, FvapiSpec.Store.objectKey reference = entry.key ∧
      FvapiSpec.Store.ObjectRead hash reference (.bytes entry.bytes) (.ok value)

theorem read_entries_blacken {hash : FvapiSpec.Store.Hash}
    {observed : FvapiSpec.Store.ObjectObservations} {cache : FvapiSpec.Store.ReadCache}
    (key : FvapiSpec.Store.ObjectKey) (good : ReadEntries hash observed cache) :
    ReadEntries hash observed (FvapiSpec.Store.blacken cache key) := by
  intro entry member
  simp only [FvapiSpec.Store.blacken, List.mem_map] at member
  obtain ⟨original, inside, shaded⟩ := member
  obtain ⟨present, reference, value, keyed, read⟩ := good original inside
  split at shaded <;> (subst shaded; exact ⟨present, reference, value, keyed, read⟩)

mutual
theorem visit_read_entries (hash : FvapiSpec.Store.Hash)
    (observed : FvapiSpec.Store.ObjectObservations) (cache final : FvapiSpec.Store.ReadCache)
    (reference : FvapiSpec.Store.ObjectRef) (value : FvapiSpec.Store.ObjectValue)
    (reads : List FvapiSpec.Store.ObjectKey)
    (trace : FvapiSpec.Store.Visit hash observed cache reference (.ok (final, value)) reads)
    (good : ReadEntries hash observed cache) : ReadEntries hash observed final := by
  cases trace with
  | reuse _ _ _ _ => exact good
  | @fresh cache final reference bytes value reads _ _ present read children =>
    apply read_entries_blacken
    apply visit_list_read_entries hash observed _ _ _ _ children
    intro entry member
    rcases List.mem_append.mp member with old | new
    · exact good entry old
    · simp only [List.mem_singleton] at new
      subst new
      exact ⟨present, reference, value, rfl, read⟩
termination_by (reads.length, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_cons]
  all_goals omega

theorem visit_list_read_entries (hash : FvapiSpec.Store.Hash)
    (observed : FvapiSpec.Store.ObjectObservations) (cache final : FvapiSpec.Store.ReadCache)
    (references : List FvapiSpec.Store.ObjectRef) (reads : List FvapiSpec.Store.ObjectKey)
    (trace : FvapiSpec.Store.VisitList hash observed cache references (.ok final) reads)
    (good : ReadEntries hash observed cache) : ReadEntries hash observed final := by
  cases references with
  | nil => cases trace; exact good
  | cons reference rest =>
    cases trace with
    | cons first remaining =>
      exact visit_list_read_entries hash observed _ _ rest _ remaining
        (visit_read_entries hash observed _ _ _ _ _ first good)
termination_by (reads.length, references.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.cons.injEq, List.length_cons, List.length_append]
  all_goals omega
end

theorem field_equal (v : Value) (name : String) :
    FvapiSpec.Store.field v name = Fvapi.Store.field v name := by
  simp only [FvapiSpec.Store.field, Fvapi.Store.field, FvapiProof.Store.Formats.member_equal]

open FvapiSpec.Store.Formats in
theorem read_entries_coherent {hash : FvapiSpec.Store.Hash}
    {observed : FvapiSpec.Store.ObjectObservations} {cache : FvapiSpec.Store.ReadCache}
    (good : ReadEntries hash observed cache) : Coherent (Convert.cacheBack cache) := by
  intro first firstMember second secondMember sameKey
  simp only [Convert.cacheBack, List.mem_map] at firstMember secondMember
  obtain ⟨a, aIn, rfl⟩ := firstMember
  obtain ⟨b, bIn, rfl⟩ := secondMember
  have keys : a.key = b.key := by
    have mapped := congrArg Convert.key sameKey
    simpa only [Convert.cacheEntryBack, FvapiProof.Store.Formats.key_roundtrip_spec] using mapped
  have observedA := (good a aIn).1
  rw [keys, (good b bIn).1] at observedA
  simp only [Convert.cacheEntryBack]
  exact congrArg FvapiSpec.StoreModel.fromBytes
    (FvapiSpec.Store.SourceRead.bytes.inj observedA).symm

open FvapiSpec.Store.Formats in
theorem read_entry_retainable (hash : FvapiSpec.Store.Hash) (entry : FvapiSpec.Store.CacheEntry)
    (reference : FvapiSpec.Store.ObjectRef) (value : FvapiSpec.Store.ObjectValue)
    (keyed : FvapiSpec.Store.objectKey reference = entry.key)
    (read : FvapiSpec.Store.ObjectRead hash reference (.bytes entry.bytes) (.ok value)) :
    Retainable (Convert.hashBack hash) (Convert.cacheEntryBack entry) := by
  obtain ⟨key, bytes, shade⟩ := entry
  dsimp only at keyed read ⊢
  subst keyed
  generalize equal : (Except.ok value :
    Except FvapiSpec.Store.ReadError FvapiSpec.Store.ObjectValue) = output at read
  cases read with
  | invalid _ => cases equal
  | length _ _ => cases equal
  | digest _ _ _ => cases equal
  | @blob r _ same valid length digest =>
    subst same
    unfold Retainable
    simp only [Convert.cacheEntryBack, FvapiSpec.Store.objectKey, Convert.keyBack,
      Convert.spaceBack]
    refine ⟨?_, ?_⟩
    · have converted := (FvapiProof.Store.Formats.object_valid (.blob r)).mpr valid
      simpa only [Convert.objectBack, Convert.blobBack, Convert.hashBack, digest, length,
        Fvapi.Store.ObjectRef.Valid, FvapiProof.Store.Formats.size_from,
        FvapiSpec.StoreModel.bytesSpecRoundTrip]
        using converted
    · simp only [Fvapi.Store.objectKey, Convert.hashBack, digest,
        FvapiSpec.StoreModel.bytesSpecRoundTrip]
  | @record r _ result same valid length digest outcome =>
    subst same
    cases result with
    | error error => simp [Except.map] at equal
    | ok payload =>
      have encoding : FvapiSpec.Store.RecordEncoding r.kind payload bytes :=
        (FvapiProof.Store.Formats.envelope_success_exact r.kind payload bytes).mp outcome
      obtain ⟨header, generic, supported, payloadAt, admissible⟩ := encoding
      obtain ⟨decodedJson, _⟩ := FvapiProof.Store.Formats.generic_decoded generic
      obtain ⟨members, rfl⟩ : ∃ members, header = .obj members := by
        obtain ⟨_, _, _, denotes, _⟩ := generic
        cases header with
        | obj members => exact ⟨members, rfl⟩
        | _ => simp [FvapiSpec.Store.envelopeSchema, FvapiSpec.Store.Denotes] at denotes
      have encodingBack : FvapiSpec.Store.RecordEncoding
          (Convert.kind (Convert.kindBack r.kind)) payload bytes := by
        rw [FvapiProof.Store.Formats.kind_roundtrip_spec]
        exact ⟨_, generic, supported, payloadAt, admissible⟩
      obtain ⟨header', json', kindAt⟩ := FvapiProof.Store.Formats.record_header_kind
        (Convert.kindBack r.kind) payload bytes encodingBack
      rw [decodedJson] at json'
      cases json'
      have envelopeBack : FvapiSpec.Store.EnvelopeOutcome
          (Convert.kind (Convert.kindBack r.kind)) bytes (.ok payload) := by
        rw [FvapiProof.Store.Formats.kind_roundtrip_spec]
        exact outcome
      have reencoded := FvapiProof.Store.Startup.reencode_record (Convert.kindBack r.kind)
        payload bytes envelopeBack
      have decodedRecord : Fvapi.Store.decodeRecord (Convert.kindBack r.kind)
          (FvapiSpec.StoreModel.fromBytes bytes) = .ok payload := by
        have mapped := (FvapiProof.Store.Formats.decode_record_exact (Convert.kindBack r.kind)
          bytes (.ok payload)).mpr envelopeBack
        cases found : Fvapi.Store.decodeRecord (Convert.kindBack r.kind)
            (FvapiSpec.StoreModel.fromBytes bytes) with
        | error error => simp [found, Except.mapError] at mapped
        | ok actual =>
          simp only [found, Except.mapError, Except.ok.injEq] at mapped
          rw [mapped]
      unfold Retainable
      simp only [Convert.cacheEntryBack, FvapiSpec.Store.objectKey, Convert.keyBack,
        Convert.spaceBack]
      refine ⟨members, Convert.kindBack r.kind, payload, decodedJson, kindAt, ?_, decodedRecord,
        ?_, ?_⟩
      · rw [← field_equal, payloadAt]
        exact FvapiProof.Bytes.toList_inj.mp reencoded
      · have converted := (FvapiProof.Store.Formats.object_valid (.record r)).mpr valid
        simpa only [Convert.objectBack, Convert.recordBack, Convert.hashBack, digest, length,
          Fvapi.Store.ObjectRef.Valid, FvapiProof.Store.Formats.size_from,
          FvapiSpec.StoreModel.bytesSpecRoundTrip]
          using converted
      · simp only [Fvapi.Store.objectKey, Convert.hashBack, digest,
          FvapiSpec.StoreModel.bytesSpecRoundTrip]

open FvapiSpec.Store.Formats in
/-- C1: a successful startup Visit's cache retains — `retainCache` succeeds and binds nothing;
replay's `bindEffect` is the only source of logical bindings. -/
theorem retain_visit_cache (hash : FvapiSpec.Store.Hash)
    (observed : FvapiSpec.Store.ObjectObservations) (root : FvapiSpec.Store.ObjectRef)
    (cache : FvapiSpec.Store.ReadCache) (value : FvapiSpec.Store.ObjectValue)
    (reads : List FvapiSpec.Store.ObjectKey)
    (visited : FvapiSpec.Store.Visit hash observed [] root (.ok (cache, value)) reads) :
    ∃ data, Fvapi.Store.Startup.retainCache (Convert.hashBack hash) (Convert.cacheBack cache) =
      .ok data ∧ Fvapi.Store.CandidateData.logical data = {} := by
  have good := visit_read_entries hash observed [] cache root value reads visited
    (fun _ member => by cases member)
  apply retain_cache_ok
  · intro entry member
    simp only [Convert.cacheBack, List.mem_map] at member
    obtain ⟨original, inside, rfl⟩ := member
    obtain ⟨_, reference, read, keyed, accepted⟩ := good original inside
    exact read_entry_retainable hash original reference read keyed accepted
  · exact read_entries_coherent good

#print axioms retain_visit_cache

end FvapiProof.Store.StartupRetain
