import FvapiProof.Store.TraversalCache

namespace FvapiProof.Store.Traversal

open FvapiSpec.Store FvapiSpec.Store.Formats FvapiProof.Store.Formats Fvapi.Json

structure SourceWorld (observed : ObjectObservations) (world : World) : Prop where
  bytes : ∀ reference, world.bytes reference =
    match observed (objectKey reference) with | .bytes bytes => some bytes | _ => none
  records : ∀ reference payload, world.records reference = some payload ↔
    ∃ bytes, world.bytes (.record reference) = some bytes ∧
      RecordEncoding reference.kind payload bytes

def ValueAt (world : World) : ObjectRef → ObjectValue → Prop
  | .blob reference, .blob bytes => world.bytes (.blob reference) = some bytes
  | .record reference, .record kind payload =>
    kind = reference.kind ∧ world.records reference = some payload
  | _, _ => False

theorem record_encoding_kind (left right : Kind) (lp rp : Value) (bytes : Bytes)
    (hl : RecordEncoding left lp bytes) (hr : RecordEncoding right rp bytes) : left = right := by
  obtain ⟨lv, lg, ls, _, _⟩ := hl
  obtain ⟨rv, rg, rs, _, _⟩ := hr
  have same := json_decode_unique lg.1 rg.1
  subst rv
  have kinds := ls.2.1.symm.trans rs.2.1
  exact Option.some.inj kinds

theorem read_bytes_facts (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (reference : ObjectRef) (bytes : Bytes)
    (present : world.bytes reference = some bytes) (result : Except ReadError ObjectValue)
    (outcome : ObjectRead hash reference (.bytes bytes) result) :
    ∀ value, result = .ok value → Stored hash world reference ∧ ValueAt world reference value := by
  cases outcome with
  | invalid invalid => intros; contradiction
  | length valid mismatch => intros; contradiction
  | digest valid length mismatch => intros; contradiction
  | blob same valid length digest =>
    cases same
    intro value accepted
    cases accepted
    exact ⟨⟨valid, bytes, present, length, digest, True.intro⟩, present⟩
  | @record reference bytes output same valid length digest envelope =>
    cases same
    intro value accepted
    cases output with
    | error error => simp [Except.map] at accepted
    | ok payload =>
      simp only [Except.map, Except.ok.injEq] at accepted
      cases accepted
      have encoding := (envelope_success_exact reference.kind payload bytes).mp envelope
      have stored := (law.records reference payload).mpr ⟨bytes, present, encoding⟩
      exact ⟨⟨valid, bytes, present, length, digest, payload, stored, encoding⟩, rfl, stored⟩

theorem read_stored (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (reference : ObjectRef) (bytes : Bytes)
    (source : observed (objectKey reference) = .bytes bytes) (value : ObjectValue)
    (outcome : ObjectRead hash reference (.bytes bytes) (.ok value)) :
    Stored hash world reference ∧ ValueAt world reference value := by
  have present : world.bytes reference = some bytes := by rw [law.bytes, source]
  exact read_bytes_facts hash observed world law reference bytes present (.ok value) outcome
    value rfl

theorem stored_same_key (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (left right : ObjectRef)
    (hl : Stored hash world left) (hr : Stored hash world right)
    (same : objectKey left = objectKey right) : left = right := by
  obtain ⟨_, lb, lbAt, ll, _, lc⟩ := hl
  obtain ⟨_, rb, rbAt, rl, _, rc⟩ := hr
  have sameBytes : world.bytes left = world.bytes right := by
    rw [law.bytes left, law.bytes right, same]
  rw [lbAt, rbAt] at sameBytes
  cases sameBytes
  have size : left.bytes = right.bytes := ll.symm.trans rl
  have digest := congrArg ObjectKey.digest same
  cases left with
  | blob left =>
    cases right with
    | record right => cases congrArg ObjectKey.space same
    | blob right =>
      apply congrArg ObjectRef.blob
      cases left
      cases right
      simp only [BlobRef.mk.injEq]
      exact ⟨digest, size⟩
  | record left =>
    cases right with
    | blob right => cases congrArg ObjectKey.space same
    | record right =>
      obtain ⟨lp, _, le⟩ := lc
      obtain ⟨rp, _, re⟩ := rc
      have kind := record_encoding_kind left.kind right.kind lp rp lb le re
      apply congrArg ObjectRef.record
      cases left
      cases right
      simp only [AnyRecordRef.mk.injEq]
      exact ⟨kind, digest, size⟩

theorem value_edges_at (world : World) (reference : ObjectRef) (value : ObjectValue)
    (matched : ValueAt world reference value) (child : ObjectRef) :
    Edge world reference child ↔ child ∈ valueEdges value := by
  cases reference with
  | blob reference =>
    cases value <;> simp [ValueAt] at matched
    simp [Edge, valueEdges]
  | record reference =>
    cases value with
    | blob bytes => simp [ValueAt] at matched
    | record kind payload =>
      obtain ⟨rfl, present⟩ := matched
      simp only [Edge, valueEdges]
      constructor
      · rintro ⟨actual, contents, same, found, member⟩
        cases same
        rw [present] at found
        cases found
        exact member
      · intro member
        exact ⟨reference, payload, rfl, present, member⟩

theorem stored_read (hash : Hash) (observed : ObjectObservations) (world : World)
    (law : SourceWorld observed world) (reference : ObjectRef) (stored : Stored hash world
      reference) :
    ∃ bytes value, observed (objectKey reference) = .bytes bytes ∧
      ObjectRead hash reference (.bytes bytes) (.ok value) ∧ ValueAt world reference value := by
  obtain ⟨valid, bytes, present, length, digest, encoding⟩ := stored
  have source : observed (objectKey reference) = .bytes bytes := by
    rw [law.bytes] at present
    cases selected : observed (objectKey reference) <;> simp [selected] at present
    cases present
    rfl
  refine ⟨bytes, ?_⟩
  cases reference with
  | blob ref => exact ⟨.blob bytes, source, ObjectRead.blob rfl valid length digest, present⟩
  | record ref =>
    obtain ⟨payload, found, encoding⟩ := encoding
    refine ⟨.record ref.kind payload, source, ?_, rfl, found⟩
    exact ObjectRead.record (result := .ok payload) rfl valid length digest
      ((envelope_success_exact ref.kind payload bytes).mpr encoding)

#print axioms stored_read
#print axioms stored_same_key
#print axioms read_stored
#print axioms value_edges_at

end FvapiProof.Store.Traversal
