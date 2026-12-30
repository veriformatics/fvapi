import FvapiProof.Store.BuiltRecord
import FvapiProof.Store.OpeningKeys
import FvapiProof.Store.StartupEnvelope
import FvapiRef.Store.TraversalDemand

open private Fvapi.Store.insertObject from Fvapi.Store.Candidates

/-! C10: what an opening keeps of the objects that its walk read = what it decoded, checked +
printed again before, on every input. -/
namespace FvapiProof.Store.OpeningKept

open Fvapi.Store Fvapi.Json
open FvapiSpec.StoreModel (toBytes fromBytes)

/-- A record's text = its payload's canonical envelope, so no reader prints it again. -/
theorem own_text {bytes : Bytes} {kind : Kind} {payload : Value}
    (own : Opening.ownRecord bytes = some (kind, payload)) :
    ∃ members, Fvapi.Json.decode bytes = .ok (.obj members) ∧
      kindOfName (textAt (.obj members) "kind") = some kind ∧
      field (.obj members) "payload" = payload ∧ decodeRecord kind bytes = .ok payload ∧
      encodeRecord kind payload = bytes := by
  have decoded := decode_of_own own
  have text : encodeRecord kind payload = bytes := by
    have outcome := (FvapiProof.Store.Formats.decode_record_exact kind (toBytes bytes)
      (.ok payload)).mp (by
        rw [show fromBytes (toBytes bytes) = bytes from FvapiSpec.StoreModel.bytesRoundTrip bytes,
          decoded]
        rfl)
    exact FvapiProof.Bytes.toList_inj.mp
      (FvapiProof.Store.Startup.reencode_record kind payload (toBytes bytes) outcome)
  have read := decoded
  unfold decodeRecord at read
  cases parsed : Fvapi.Json.decode bytes with
  | error error => simp [parsed] at read
  | ok envelope =>
    simp only [parsed] at read
    split at read
    case isFalse => cases read
    rename_i generic
    obtain ⟨members, rfl⟩ : ∃ members, envelope = .obj members := by
      have denotes := generic.2.1
      cases envelope with
      | obj members => exact ⟨members, rfl⟩
      | _ => simp [envelopeSchema, Denotes] at denotes
    exact ⟨members, rfl, decodePayload_kind read,
      (decodePayload_field read).symm, decoded, text⟩

theorem retainKept_eq (hash : Hash) (data : CandidateData) (item : CacheEntry)
    (known : Option Known) :
    Opening.retainKept hash data (item, known) =
      Fvapi.Store.Startup.retainEntry hash data item := by
  unfold Opening.retainKept
  cases known with
  | none => rfl
  | some seen =>
    dsimp only
    split
    case isFalse => rfl
    rename_i own
    obtain ⟨space, same⟩ := own
    obtain ⟨value, found⟩ := seen.own
    rw [same] at found
    obtain ⟨members, parsed, named, payload, decoded, text⟩ := own_text found
    have built : decodeBuilt seen.kind value item.bytes = .ok value := by
      have law := BuiltRecord.decodeBuilt_eq seen.kind value
      rwa [text, decoded] at law
    unfold Fvapi.Store.Startup.retainEntry CandidateData.putRecord CandidateData.putText
    simp only [space, parsed, named, payload, text, built]
    by_cases valid : (⟨seen.kind, hash item.bytes, item.bytes.size⟩ : AnyRecordRef).Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte]
      cases Fvapi.Store.insertObject data
        (.record ⟨seen.kind, hash item.bytes, item.bytes.size⟩) item.bytes <;> rfl
    · simp only [valid, not_false_eq_true, ↓reduceIte]
      rfl

theorem paired_fst (kept : Array (Option Known)) (cache : ReadCache) :
    (Opening.paired kept cache).map Prod.fst = cache := by
  unfold Opening.paired
  apply List.ext_getElem <;> simp

/-- The kept records give `retainCache`'s root data. -/
theorem retain_eq (hash : Hash) (kept : Array (Option Known)) (cache : ReadCache) :
    (Opening.paired kept cache).foldlM (Opening.retainKept hash) {} =
      Fvapi.Store.Startup.retainCache hash cache := by
  have step : Opening.retainKept hash = fun data object =>
      Fvapi.Store.Startup.retainEntry hash data object.1 :=
    funext fun data => funext fun object => retainKept_eq hash data object.1 object.2
  unfold Fvapi.Store.Startup.retainCache
  conv => rhs; rw [← paired_fst kept cache]
  rw [step, List.foldlM_map]

/-- The kept records = the objects decoded one by one. -/
theorem seen_eq (texts : Texts) (kept : Array (Option Known)) (cache : ReadCache) :
    ((Opening.paired kept cache).map fun (item, known) => Opening.visited texts known item) =
      cache.map (Opening.visited texts none) := by
  have each : (fun (object : CacheEntry × Option Known) =>
      Opening.visited texts object.2 object.1) = Opening.visited texts none ∘ Prod.fst :=
    funext fun object => FvapiProof.Store.OpeningKeys.visited_known texts object.2 object.1
  conv => rhs; rw [← paired_fst kept cache]
  rw [List.map_map, ← each]

end FvapiProof.Store.OpeningKept
