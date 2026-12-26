import FvapiProof.Bytes
import FvapiProof.Store.Formats.Schema
import FvapiProof.Store.Formats.Model

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats

open Fvapi.Json FvapiSpec.Store
open FvapiSpec.StoreModel (toBytes fromBytes)

@[simp] theorem size_from (bytes : Bytes) : (fromBytes bytes).size = bytes.length := rfl

theorem json_decode_unique {bytes : Bytes} {left right : Value}
    (hl : FvapiSpec.Json.Outcome bytes (.ok left))
    (hr : FvapiSpec.Json.Outcome bytes (.ok right)) : left = right := by
  have dl : Fvapi.Json.decode (fromBytes bytes) = .ok left :=
    (FvapiProof.Json.decode_exact _ _).mpr hl
  have dr : Fvapi.Json.decode (fromBytes bytes) = .ok right :=
    (FvapiProof.Json.decode_exact _ _).mpr hr
  exact Except.ok.inj (dl.symm.trans dr)

theorem generic_value_iff (bytes : Bytes) (v : Value)
    (decoded : Fvapi.Json.decode (fromBytes bytes) = .ok v) :
    Fvapi.Store.GenericValue (fromBytes bytes) v ↔ GenericEnvelope bytes v := by
  have outcome : FvapiSpec.Json.Outcome bytes (.ok v) :=
    (FvapiProof.Json.decode_exact _ _).mp decoded
  have valid := FvapiProof.Json.decode_valid _ _ decoded
  have shape := (schema_exact (Fvapi.Store.envelopeSchema .object) v).trans
    (by rw [envelope_schema])
  constructor
  · rintro ⟨same, fields, order⟩
    exact ⟨outcome, valid, (congrArg toBytes same).trans (FvapiProof.Json.print_exact v),
      shape.mp fields, order⟩
  · rintro ⟨_, _, same, fields, order⟩
    exact ⟨FvapiProof.Bytes.toList_inj.mp (same.trans (FvapiProof.Json.print_exact v).symm),
      shape.mpr fields, order⟩

theorem generic_decoded {bytes : Bytes} {v : Value} (h : GenericEnvelope bytes v) :
    Fvapi.Json.decode (fromBytes bytes) = .ok v ∧ Fvapi.Store.GenericValue (fromBytes bytes) v := by
  have decoded : Fvapi.Json.decode (fromBytes bytes) = .ok v :=
    (FvapiProof.Json.decode_exact _ _).mpr h.1
  exact ⟨decoded, (generic_value_iff bytes v decoded).mpr h⟩

theorem generic_unique {bytes : Bytes} {left right : Value}
    (hl : GenericEnvelope bytes left) (hr : GenericEnvelope bytes right) : left = right :=
  json_decode_unique hl.1 hr.1

theorem generic_requires_strings {bytes : Bytes} {v : Value} (h : GenericEnvelope bytes v) :
    ∀ item ∈ arrayAt v "requires", ∃ name, item = .str name := by
  have fields := h.2.2.2.1
  cases v with
  | null | bool _ | int _ | str _ | arr _ => cases fields
  | obj members =>
    have required := fields.2.2.2.2.2.1
    cases hm : member (.obj members) "requires" with
    | none => simp only [hm] at required; cases required
    | some child =>
      simp only [hm] at required
      cases child with
      | null | bool _ | int _ | str _ | obj _ => cases required
      | arr items =>
        intro item membership
        have kind := required.2.2 item (by simpa only [arrayAt, hm] using membership)
        cases item with
        | null | bool _ | int _ | arr _ | obj _ => cases kind
        | str name => exact ⟨name, rfl⟩

theorem string_list_empty_iff (items : List Value)
    (strings : ∀ item ∈ items, ∃ name, item = .str name) :
    stringList items = [] ↔ items = [] := by
  cases items with
  | nil => simp [stringList]
  | cons item rest =>
    obtain ⟨name, rfl⟩ := strings item (by simp)
    simp [stringList]

theorem generic_requires_empty {bytes : Bytes} {v : Value} (h : GenericEnvelope bytes v) :
    stringList (arrayAt v "requires") = [] ↔ arrayAt v "requires" = [] :=
  string_list_empty_iff _ (generic_requires_strings h)

theorem payload_outcome (expected : Fvapi.Store.Kind) {bytes : Bytes} {v : Value}
    (generic : GenericEnvelope bytes v) : EnvelopeOutcome (Convert.kind expected) bytes
      ((Fvapi.Store.decodePayload expected v).mapError Convert.error) := by
  unfold Fvapi.Store.decodePayload
  by_cases badFormat : Fvapi.Store.textAt v "format" ≠ "fvapi.store.v1"
  · simp only [ite_eq_left badFormat]
    exact .unsupported generic (.format badFormat)
  · simp only [ite_eq_right badFormat]
    have format : textAt v "format" = "fvapi.store.v1" := Classical.byContradiction badFormat
    cases hk : Fvapi.Store.kindOfName (Fvapi.Store.textAt v "kind") with
    | none =>
      dsimp only
      have unknown : kindOfName (textAt v "kind") = none := by
        simpa only [text_equal, hk, Option.map_none] using
          (kind_of_name (textAt v "kind")).symm
      exact .unsupported generic (.kind format unknown)
    | some actual =>
      dsimp only
      have known : kindOfName (textAt v "kind") = some (Convert.kind actual) := by
        simpa only [text_equal, hk, Option.map_some] using
          (kind_of_name (textAt v "kind")).symm
      by_cases badVersion : Fvapi.Store.numberAt v "version" ≠ 1
      · simp only [ite_eq_left badVersion]
        exact .unsupported generic (.version format known badVersion)
      · simp only [ite_eq_right badVersion]
        have version : numberAt v "version" = 1 := Classical.byContradiction badVersion
        cases hr : Fvapi.Store.stringList (Fvapi.Store.arrayAt v "requires") with
        | cons name rest =>
          dsimp only
          have requires : stringList (arrayAt v "requires") = name :: rest := hr
          exact .unsupported generic (.feature format known version (by rw [requires]; rfl))
        | nil =>
          dsimp only
          have requires : stringList (arrayAt v "requires") = [] := hr
          have supported : Supported v (Convert.kind actual) :=
            ⟨format, known, version, (generic_requires_empty generic).mp requires⟩
          by_cases wrong : actual ≠ expected
          · simp only [ite_eq_left wrong]
            apply EnvelopeOutcome.wrongKind generic supported
            intro same
            exact wrong (by simpa only [kind_back] using congrArg Convert.kindBack same)
          · simp only [ite_eq_right wrong]
            have equality : actual = expected := Classical.byContradiction wrong
            subst actual
            by_cases accepted :
                Fvapi.Store.PayloadAdmissible expected (Fvapi.Store.field v "payload")
            · simp only [ite_eq_left accepted]
              exact .ok generic supported ((payload_admissible expected _).mp accepted)
            · simp only [ite_eq_right accepted]
              exact .badPayload generic supported
                (fun h => accepted ((payload_admissible expected _).mpr h))

theorem decode_record_outcome (expected : Fvapi.Store.Kind) (bytes : Bytes) :
    EnvelopeOutcome (Convert.kind expected) bytes
      ((Fvapi.Store.decodeRecord expected (fromBytes bytes)).mapError Convert.error) := by
  unfold Fvapi.Store.decodeRecord
  cases decoded : Fvapi.Json.decode (fromBytes bytes) with
  | error error =>
    dsimp only
    apply EnvelopeOutcome.generic
    intro value generic
    have accepted := (generic_decoded generic).1
    rw [decoded] at accepted
    cases accepted
  | ok value =>
    dsimp only
    by_cases accepted : Fvapi.Store.GenericValue (fromBytes bytes) value
    · simp only [ite_eq_left accepted]
      exact payload_outcome expected ((generic_value_iff bytes value decoded).mp accepted)
    · simp only [ite_eq_right accepted]
      apply EnvelopeOutcome.generic
      intro other generic
      have decodedOther := (generic_decoded generic).1
      rw [decoded] at decodedOther
      cases Except.ok.inj decodedOther
      exact accepted ((generic_value_iff bytes value decoded).mpr generic)

theorem production_kind {v : Value} {kind : Kind}
    (known : kindOfName (textAt v "kind") = some kind) :
    Fvapi.Store.kindOfName (Fvapi.Store.textAt v "kind") = some (Convert.kindBack kind) := by
  have back := (kind_of_name_back (textAt v "kind")).symm
  rw [known] at back
  simpa only [Option.map_some, text_equal] using back

theorem payload_supported (expected actual : Fvapi.Store.Kind) (v : Value)
    (supported : Supported v (Convert.kind actual)) :
    (Fvapi.Store.decodePayload expected v).mapError Convert.error =
      if actual ≠ expected then .error (.corrupt .expectedKind)
      else if Fvapi.Store.PayloadAdmissible expected (Fvapi.Store.field v "payload") then
        .ok (field v "payload") else .error (.corrupt .payload) := by
  have format : Fvapi.Store.textAt v "format" = "fvapi.store.v1" := supported.1
  have known : Fvapi.Store.kindOfName (Fvapi.Store.textAt v "kind") = some actual := by
    simpa only [kind_back] using production_kind supported.2.1
  have version : Fvapi.Store.numberAt v "version" = 1 := supported.2.2.1
  have requires : Fvapi.Store.arrayAt v "requires" = [] := supported.2.2.2
  have formatNot : ¬ Fvapi.Store.textAt v "format" ≠ "fvapi.store.v1" := fun bad => bad format
  have versionNot : ¬ Fvapi.Store.numberAt v "version" ≠ 1 := fun bad => bad version
  simp only [Fvapi.Store.decodePayload, ite_eq_right formatNot, known,
    ite_eq_right versionNot, requires, Fvapi.Store.stringList, List.filterMap_nil]
  by_cases wrong : actual ≠ expected
  · simp [wrong, Except.mapError, Convert.error, Convert.stage]
  · by_cases accepted : Fvapi.Store.PayloadAdmissible expected (Fvapi.Store.field v "payload")
    · simp [wrong, accepted, Except.mapError]
    · simp [wrong, accepted, Except.mapError, Convert.error, Convert.stage]

theorem payload_unsupported (expected : Fvapi.Store.Kind) {v : Value} {d : Declaration}
    (unsupported : Unsupported v d) :
    (Fvapi.Store.decodePayload expected v).mapError Convert.error = .error (.unsupported d) := by
  cases unsupported with
  | format bad =>
    have bad' : Fvapi.Store.textAt v "format" ≠ "fvapi.store.v1" := bad
    simp [Fvapi.Store.decodePayload, bad', Except.mapError, Convert.error, Convert.declaration]
  | kind format unknown =>
    have format' : Fvapi.Store.textAt v "format" = "fvapi.store.v1" := format
    have unknown' : Fvapi.Store.kindOfName (Fvapi.Store.textAt v "kind") = none := by
      have back := (kind_of_name_back (textAt v "kind")).symm
      rw [unknown] at back
      simpa only [Option.map_none, text_equal] using back
    simp [Fvapi.Store.decodePayload, format', unknown', Except.mapError, Convert.error,
      Convert.declaration, text_equal]
  | version format known bad =>
    have format' : Fvapi.Store.textAt v "format" = "fvapi.store.v1" := format
    have known' := production_kind known
    have bad' : Fvapi.Store.numberAt v "version" ≠ 1 := bad
    simp [Fvapi.Store.decodePayload, format', known', bad', Except.mapError, Convert.error,
      Convert.declaration, number_equal]
  | feature format known version requires =>
    have format' : Fvapi.Store.textAt v "format" = "fvapi.store.v1" := format
    have known' := production_kind known
    have version' : Fvapi.Store.numberAt v "version" = 1 := version
    have requires' : Fvapi.Store.stringList (Fvapi.Store.arrayAt v "requires") =
        _ :: (Fvapi.Store.stringList (Fvapi.Store.arrayAt v "requires")).tail := requires
    have formatNot : ¬ Fvapi.Store.textAt v "format" ≠ "fvapi.store.v1" := fun bad => bad format'
    have versionNot : ¬ Fvapi.Store.numberAt v "version" ≠ 1 := fun bad => bad version'
    simp only [Fvapi.Store.decodePayload, ite_eq_right formatNot, known', ite_eq_right versionNot]
    rw [requires']
    rfl

theorem envelope_outcome_decoder {expected : Fvapi.Store.Kind} {bytes : Bytes}
    {result : Except ReadError Value} (h : EnvelopeOutcome (Convert.kind expected) bytes result) :
    (Fvapi.Store.decodeRecord expected (fromBytes bytes)).mapError Convert.error = result := by
  cases h with
  | generic absent =>
    unfold Fvapi.Store.decodeRecord
    cases decoded : Fvapi.Json.decode (fromBytes bytes) with
    | error _ => rfl
    | ok value =>
      dsimp only
      by_cases good : Fvapi.Store.GenericValue (fromBytes bytes) value
      · exact False.elim (absent value ((generic_value_iff bytes value decoded).mp good))
      · simp [good, Except.mapError, Convert.error, Convert.stage]
  | unsupported generic unsupported =>
    obtain ⟨decoded, good⟩ := generic_decoded generic
    simp only [Fvapi.Store.decodeRecord, decoded, ite_eq_left good]
    exact payload_unsupported expected unsupported
  | @wrongKind v actual generic supported wrong =>
    obtain ⟨decoded, good⟩ := generic_decoded generic
    simp only [Fvapi.Store.decodeRecord, decoded, ite_eq_left good]
    have supported' : Supported v (Convert.kind (Convert.kindBack actual)) := by
      simpa only [kind_forward] using supported
    rw [payload_supported expected (Convert.kindBack actual) v supported']
    have wrong' : Convert.kindBack actual ≠ expected := by
      intro same
      apply wrong
      have converted := congrArg Convert.kind same
      simpa only [kind_forward] using converted
    simp only [ite_eq_left wrong']
  | badPayload generic supported rejected =>
    obtain ⟨decoded, good⟩ := generic_decoded generic
    simp only [Fvapi.Store.decodeRecord, decoded, ite_eq_left good]
    rw [payload_supported expected expected _ supported]
    have rejected' : ¬ Fvapi.Store.PayloadAdmissible expected (Fvapi.Store.field _ "payload") :=
      fun h => rejected ((payload_admissible expected _).mp h)
    simp [rejected']
  | ok generic supported accepted =>
    obtain ⟨decoded, good⟩ := generic_decoded generic
    simp only [Fvapi.Store.decodeRecord, decoded, ite_eq_left good]
    rw [payload_supported expected expected _ supported]
    have accepted' : Fvapi.Store.PayloadAdmissible expected (Fvapi.Store.field _ "payload") :=
      (payload_admissible expected _).mpr accepted
    simp [accepted']

theorem decode_record_exact (expected : Fvapi.Store.Kind) (bytes : Bytes)
    (result : Except ReadError Value) :
    (Fvapi.Store.decodeRecord expected (fromBytes bytes)).mapError Convert.error = result ↔
      EnvelopeOutcome (Convert.kind expected) bytes result := by
  constructor
  · intro same
    rw [← same]
    exact decode_record_outcome expected bytes
  · exact envelope_outcome_decoder

theorem envelope_model_exact : FvapiSpec.StoreCoherence.EnvelopeModelExact := by
  intro expected bytes
  refine ⟨(Fvapi.Store.decodeRecord (Convert.kindBack expected)
    (fromBytes bytes)).mapError Convert.error, ?_, ?_⟩
  · simpa only [kind_forward] using decode_record_outcome (Convert.kindBack expected) bytes
  · intro other accepted
    apply envelope_outcome_decoder
    simpa only [kind_forward] using accepted

#print axioms decode_record_exact
#print axioms envelope_model_exact

theorem current_value_iff (bytes : Bytes) (v : Value)
    (decoded : Fvapi.Json.decode (fromBytes bytes) = .ok v) :
    (fromBytes bytes = Fvapi.Json.print v ∧ Fvapi.Store.Denotes Fvapi.Store.currentSchema v) ↔
      CurrentEncoding v bytes := by
  have outcome : FvapiSpec.Json.Outcome bytes (.ok v) :=
    (FvapiProof.Json.decode_exact _ _).mp decoded
  have valid := FvapiProof.Json.decode_valid _ _ decoded
  have shape := (schema_exact Fvapi.Store.currentSchema v).trans (by rw [current_schema])
  constructor
  · rintro ⟨same, fields⟩
    exact ⟨outcome, valid, (congrArg toBytes same).trans (FvapiProof.Json.print_exact v),
      shape.mp fields⟩
  · rintro ⟨_, _, same, fields⟩
    exact ⟨FvapiProof.Bytes.toList_inj.mp (same.trans (FvapiProof.Json.print_exact v).symm),
      shape.mpr fields⟩

theorem current_decoded {bytes : Bytes} {v : Value} (h : CurrentEncoding v bytes) :
    Fvapi.Json.decode (fromBytes bytes) = .ok v ∧
      fromBytes bytes = Fvapi.Json.print v ∧
        Fvapi.Store.Denotes Fvapi.Store.currentSchema v := by
  have decoded : Fvapi.Json.decode (fromBytes bytes) = .ok v :=
    (FvapiProof.Json.decode_exact _ _).mpr h.1
  exact ⟨decoded, (current_value_iff bytes v decoded).mpr h⟩

theorem decode_current_outcome (bytes : Bytes) :
    CurrentOutcome bytes
      ((Fvapi.Store.decodeCurrent (fromBytes bytes)).mapError Convert.error) := by
  unfold Fvapi.Store.decodeCurrent
  cases decoded : Fvapi.Json.decode (fromBytes bytes) with
  | error _ =>
    apply CurrentOutcome.bad
    intro value encoding
    have accepted := (current_decoded encoding).1
    rw [decoded] at accepted
    cases accepted
  | ok value =>
    dsimp only
    by_cases good : fromBytes bytes = Fvapi.Json.print value ∧
        Fvapi.Store.Denotes Fvapi.Store.currentSchema value
    · simp only [ite_eq_left good]
      exact .ok ((current_value_iff bytes value decoded).mp good)
    · simp only [ite_eq_right good]
      apply CurrentOutcome.bad
      intro other encoding
      have decodedOther := (current_decoded encoding).1
      rw [decoded] at decodedOther
      cases Except.ok.inj decodedOther
      exact good ((current_value_iff bytes value decoded).mpr encoding)

theorem current_outcome_decoder {bytes : Bytes} {result : Except ReadError Value}
    (h : CurrentOutcome bytes result) :
    (Fvapi.Store.decodeCurrent (fromBytes bytes)).mapError Convert.error = result := by
  cases h with
  | bad absent =>
    unfold Fvapi.Store.decodeCurrent
    cases decoded : Fvapi.Json.decode (fromBytes bytes) with
    | error _ => rfl
    | ok value =>
      dsimp only
      by_cases good : fromBytes bytes = Fvapi.Json.print value ∧
          Fvapi.Store.Denotes Fvapi.Store.currentSchema value
      · exact False.elim (absent value ((current_value_iff bytes value decoded).mp good))
      · simp [good, Except.mapError, Convert.error, Convert.stage]
  | ok encoding =>
    obtain ⟨decoded, good⟩ := current_decoded encoding
    simp only [Fvapi.Store.decodeCurrent, decoded, ite_eq_left good]
    rfl

theorem decode_current_exact (bytes : Bytes) (result : Except ReadError Value) :
    (Fvapi.Store.decodeCurrent (fromBytes bytes)).mapError Convert.error = result ↔
      CurrentOutcome bytes result := by
  constructor
  · intro same
    rw [← same]
    exact decode_current_outcome bytes
  · exact current_outcome_decoder

theorem current_model_exact : FvapiSpec.StoreCoherence.CurrentModelExact := by
  intro bytes
  exact ⟨(Fvapi.Store.decodeCurrent (fromBytes bytes)).mapError Convert.error,
    decode_current_outcome bytes, fun _ accepted => current_outcome_decoder accepted⟩

theorem make_envelope (kind : Fvapi.Store.Kind) (payload : Value) :
    Fvapi.Store.makeEnvelope kind payload = makeEnvelope (Convert.kind kind) payload := by
  simp only [Fvapi.Store.makeEnvelope, makeEnvelope, kind_name]
  rfl

theorem encode_record_exact (kind : Fvapi.Store.Kind) (payload : Value) :
    toBytes (Fvapi.Store.encodeRecord kind payload) =
      FvapiSpec.Json.canonical (makeEnvelope (Convert.kind kind) payload) := by
  unfold Fvapi.Store.encodeRecord
  exact (FvapiProof.Json.print_exact _).trans (congrArg _ (make_envelope kind payload))

theorem encode_current_exact (value : Value) :
    toBytes (Fvapi.Store.encodeCurrent value) = FvapiSpec.Json.canonical value :=
  FvapiProof.Json.print_exact value

#print axioms decode_current_exact
#print axioms current_model_exact
#print axioms encode_record_exact
#print axioms encode_current_exact

theorem record_read_map (kind : Kind) (result : Except Fvapi.Store.ReadError Value) :
    ((result.map (Fvapi.Store.ObjectValue.record (Convert.kindBack kind))).mapError
      Convert.error).map
      Convert.value = (result.mapError Convert.error).map (ObjectValue.record kind) := by
  cases result <;> simp [Except.map, Except.mapError, Convert.value, kind_forward]

theorem read_object_outcome (hash : Hash) (ref : ObjectRef) (source : SourceRead) :
    ObjectRead hash ref source (Convert.read hash ref source) := by
  unfold Convert.read Fvapi.Store.readObject
  by_cases valid : ref.Valid
  · have valid' := (object_valid ref).mpr valid
    have double : ¬ ¬ (Convert.objectBack ref).Valid := fun bad => bad valid'
    simp only [ite_eq_right double]
    cases source with
    | missing => exact .missing valid
    | wrongNode => exact .wrongNode valid
    | io op errno secondary => exact .io valid
    | bytes bytes =>
      dsimp only [Convert.sourceBack]
      by_cases length : bytes.length = ref.bytes
      · have length' : (fromBytes bytes).size = (Convert.objectBack ref).bytes := by
          simpa only [object_bytes, size_from] using length
        have lengthNot : ¬ (fromBytes bytes).size ≠ (Convert.objectBack ref).bytes :=
          fun bad => bad length'
        simp only [ite_eq_right lengthNot]
        by_cases digest : hash bytes = ref.digest
        · have digest' : Convert.hashBack hash (fromBytes bytes) =
              (Convert.objectBack ref).digest := by
            simp only [Convert.hashBack, object_digest, digest_back_injective]
            exact digest
          have digestNot : ¬ Convert.hashBack hash (fromBytes bytes) ≠
              (Convert.objectBack ref).digest := fun bad => bad digest'
          simp only [ite_eq_right digestNot]
          cases ref with
          | blob r => exact .blob rfl valid length digest
          | record r =>
            dsimp only [Convert.objectBack, Convert.recordBack]
            rw [record_read_map]
            apply ObjectRead.record rfl valid length digest
            simpa only [kind_forward] using decode_record_outcome (Convert.kindBack r.kind) bytes
        · have digest' : Convert.hashBack hash (fromBytes bytes) ≠
              (Convert.objectBack ref).digest := by
            simp only [ne_eq, Convert.hashBack, object_digest, digest_back_injective]
            exact digest
          simp only [ite_eq_left digest']
          exact .digest valid length digest
      · have length' : (fromBytes bytes).size ≠ (Convert.objectBack ref).bytes := by
          simpa only [object_bytes, size_from] using length
        simp only [ite_eq_left length']
        exact .length valid length
  · have invalid : ¬ (Convert.objectBack ref).Valid :=
      fun good => valid ((object_valid ref).mp good)
    simp only [ite_eq_left invalid]
    exact .invalid valid

theorem object_outcome_decoder {hash : Hash} {ref : ObjectRef} {source : SourceRead}
    {result : Except ReadError ObjectValue} (h : ObjectRead hash ref source result) :
    Convert.read hash ref source = result := by
  cases h with
  | invalid bad =>
    simp [Convert.read, Fvapi.Store.readObject, bad, Except.mapError, Except.map,
      Convert.error, Convert.stage]
  | missing valid =>
    simp [Convert.read, Fvapi.Store.readObject, valid, Convert.sourceBack, Except.mapError,
      Except.map, Convert.error, Convert.stage]
  | wrongNode valid =>
    simp [Convert.read, Fvapi.Store.readObject, valid, Convert.sourceBack, Except.mapError,
      Except.map, Convert.error, Convert.stage]
  | io valid =>
    simp [Convert.read, Fvapi.Store.readObject, valid, Convert.sourceBack, Except.mapError,
      Except.map, Convert.error]
  | length valid bad =>
    simp [Convert.read, Fvapi.Store.readObject, valid, Convert.sourceBack, object_bytes, bad,
      Except.mapError, Except.map, Convert.error, Convert.stage]
  | digest valid length bad =>
    simp [Convert.read, Fvapi.Store.readObject, valid, Convert.sourceBack, length,
      Convert.hashBack, bad, Except.mapError, Except.map, Convert.error, Convert.stage]
  | @blob r bytes same valid length digest =>
    cases same
    have valid' := (object_valid (.blob r)).mpr valid
    have double : ¬ ¬ (Convert.objectBack (.blob r)).Valid := fun bad => bad valid'
    simp only [Convert.read, Fvapi.Store.readObject, ite_eq_right double]
    simp [Convert.sourceBack, length, Convert.hashBack, digest, Convert.objectBack,
      Convert.blobBack, Convert.digestBack, Fvapi.Store.ObjectRef.bytes,
      Fvapi.Store.ObjectRef.digest,
      Except.mapError, Except.map, Convert.value]
  | @record r bytes output same valid length digest outcome =>
    cases same
    unfold Convert.read Fvapi.Store.readObject
    have valid' := (object_valid (.record r)).mpr valid
    have double : ¬ ¬ (Convert.objectBack (.record r)).Valid := fun bad => bad valid'
    simp only [ite_eq_right double, Convert.sourceBack, object_bytes]
    have lengthNot : ¬ (fromBytes bytes).size ≠ ObjectRef.bytes (.record r) :=
      fun bad => bad length
    simp only [ite_eq_right lengthNot]
    have digest' : Convert.hashBack hash (fromBytes bytes) =
        (Convert.objectBack (.record r)).digest := by
      simp only [Convert.hashBack, object_digest, digest_back_injective]
      exact digest
    have digestNot : ¬ Convert.hashBack hash (fromBytes bytes) ≠
        (Convert.objectBack (.record r)).digest := fun bad => bad digest'
    simp only [ite_eq_right digestNot]
    dsimp only [Convert.objectBack, Convert.recordBack]
    rw [record_read_map]
    have decoded : (Fvapi.Store.decodeRecord (Convert.kindBack r.kind)
        (fromBytes bytes)).mapError Convert.error = output := by
      apply envelope_outcome_decoder
      simpa only [kind_forward] using outcome
    rw [decoded]

theorem read_object_exact (hash : Hash) (ref : ObjectRef) (source : SourceRead)
    (result : Except ReadError ObjectValue) :
    Convert.read hash ref source = result ↔ ObjectRead hash ref source result := by
  constructor
  · intro same
    rw [← same]
    exact read_object_outcome hash ref source
  · exact object_outcome_decoder

#print axioms read_object_exact

end FvapiProof.Store.Formats
