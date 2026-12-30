import FvapiProof.Store.ActiveSites
import FvapiProof.Store.CrashClosure
import FvapiProof.Store.LiveUse
import FvapiProof.Store.ServeRead

/-! What a command that is taken on refers to (contract `docs/contracts/U4B-native.md` § 4, N3; R8):
the check that a submission passes = `FvapiSpec.StoreServe.Secured`. -/

open private Fvapi.Store.Session.named Fvapi.Store.Session.passing from Fvapi.Store.Session
open private Fvapi.Store.DevCommand.expectedAudit Fvapi.Store.DevCommand.record
  from Fvapi.Store.DevCommand

namespace FvapiProof.Store.ServeWhole

open Fvapi.Json (Value)
open Fvapi.Store
open Fvapi.Store.Session (SessionOf whole)
open FvapiSpec.Store.Formats
open FvapiSpec.StoreModel (toBytes toState toContext)
open FvapiSpec.StoreServe (Names Secured)
open FvapiProof.Store.CrashClosure (walk_reaches)
open FvapiProof.Store.LiveExact (LiveExact)

variable {hash : Hash} {root : SealedRoot} {objects : List (ObjectKey × Bytes)} {command : Value}

/-- What is named, in the engine's words. -/
theorem names_named {reference : FvapiSpec.Store.ObjectRef}
    (names : Names command objects reference) :
    ∃ own, Convert.object own = reference ∧ own ∈ Fvapi.Store.Session.named objects command := by
  unfold Fvapi.Store.Session.named
  rcases names with inside | ⟨object, among, space, kind, payload, encoding, inside⟩
  · rw [← Formats.references_exact] at inside
    obtain ⟨own, among, rfl⟩ := List.mem_map.mp inside
    exact ⟨own, rfl, List.mem_append_left _ among⟩
  · obtain ⟨own, rfl⟩ : ∃ own, Convert.kind own = kind :=
      ⟨Convert.kindBack kind, Formats.kind_roundtrip_spec kind⟩
    rw [← Formats.payload_edges_exact] at inside
    obtain ⟨child, edge, rfl⟩ := List.mem_map.mp inside
    refine ⟨child, rfl, List.mem_append_right _ (List.mem_flatMap.mpr ⟨object, among, ?_⟩)⟩
    obtain ⟨envelope, generic, supported, same, good⟩ := encoding
    have read := (Formats.decode_record_exact own (toBytes object.2) (.ok payload)).mpr
      (same ▸ .ok generic supported (same ▸ good))
    rw [FvapiSpec.StoreModel.bytesRoundTrip] at read
    have decoded : decodeRecord own object.2 = .ok payload := by
      cases result : decodeRecord own object.2 with
      | error error => rw [result] at read; cases read
      | ok value => rw [result] at read; cases read; rfl
    obtain ⟨value, decodes, is⟩ := AdmissionLoans.decodeRecord_ok decoded
    obtain ⟨value', decodes', named⟩ := LiveWalk.decodeRecord_kind decoded
    rw [decodes] at decodes'
    cases decodes'
    obtain ⟨⟨space', digest⟩, bytes⟩ := object
    dsimp only at space
    subst space
    simp only [liveNewOf, decodes, named, Option.map_some, Option.getD_some, ← is]
    exact edge

/-- An entry of the live set = an object that the root's generation reaches, under this very
reference. -/
theorem live_reached (exact : LiveExact hash root.data.observe root.live root.reference)
    {own : ObjectRef} {entry : LiveEntry} (found : root.live.find? (objectKey own) = some entry)
    (is : entry.ref = own) : FvapiSpec.Store.Reachable (Convert.world root.data.world)
      [Convert.object (.record root.reference)] (Convert.object own) := by
  obtain ⟨keys, all⟩ := walk_reaches exact
  obtain ⟨final, reads, held, visited, same, E⟩ := exact
  obtain ⟨-, bytes, value, observed, read, -⟩ := E.entry _ entry found
  have inside := (same _).mp ((E.support _).mp ⟨entry, found⟩)
  rw [visited] at keys
  obtain ⟨other, reached, named⟩ := (keys _).mp inside
  obtain ⟨other, rfl⟩ : ∃ back, Convert.object back = other :=
    ⟨Convert.objectBack other, Formats.object_roundtrip_spec other⟩
  rw [← Formats.key_of_object, Formats.key_roundtrip_prod] at named
  obtain ⟨_, _, source, again, -⟩ := Traversal.stored_read _ _ _
    (WriterLogical.data_source_world root.data) _ (all _ reached)
  have again := LiveClosure.prod_read again
  rw [← Formats.key_of_object, Formats.key_roundtrip_prod, named, observed] at source
  cases source
  rw [Formats.object_roundtrip_prod] at again
  rw [is] at read
  rw [LiveWalk.readObject_unique read again named.symm]
  exact reached

/-- The audit that a row's update names as its own is the one that it is about to write. -/
theorem audit_own {own : ObjectRef} {bytes : Bytes}
    (is : ActiveWork.auditView hash {} [command] (objectKey own) = .bytes bytes)
    (exact : own = .record ⟨.requestRecord, hash bytes, bytes.size⟩) :
    FvapiSpec.Store.textAt command "type" = "row-update" ∧ ∀ state content,
      Convert.object own = .record
        (FvapiSpec.StoreServe.updateAudit (Convert.hash hash) state
          ⟨FvapiSpec.StoreServe.actorAt (FvapiSpec.Store.field (FvapiSpec.Store.field command
              "context") "actor"),
            FvapiSpec.Store.numberAt (FvapiSpec.Store.field command "context") "received_ms",
            content⟩ command) := by
  have found : ActiveWork.auditView.auditAt hash (objectKey own) command = some bytes := by
    unfold ActiveWork.auditView at is
    cases found : ActiveWork.auditView.auditAt hash (objectKey own) command with
    | none =>
      simp only [List.findSome?, found] at is
      split at is
      · cases is
      · next read other =>
        exact absurd rfl other
    | some other =>
      simp only [List.findSome?, found] at is
      split at is
      · cases is
        rfl
      · next read other =>
        exact absurd rfl other
  unfold ActiveWork.auditView.auditAt at found
  split at found
  case isFalse => cases found
  obtain ⟨⟨key, made⟩, mine, rfl⟩ := Option.map_eq_some_iff.mp found
  unfold DevCommand.ownAudit at mine
  split at mine
  · cases mine
  next isUpdate =>
  have isUpdate := Decidable.not_not.mp isUpdate
  split at mine
  · cases mine
  next supplied given =>
  dsimp only at mine
  split at mine
  case isFalse => cases mine
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj mine)
  refine ⟨by rw [Formats.text_equal]; exact isUpdate, fun state content => ?_⟩
  have written := ServeRead.audit_same hash (FvapiSpec.StoreModel.fromState state)
    ⟨DevCommand.actor (field (field command "context") "actor"),
      numberAt (field command "context") "received_ms", content⟩ command
  rw [FvapiSpec.StoreModel.stateSpecRoundTrip] at written
  have context : toContext ⟨DevCommand.actor (field (field command "context") "actor"),
      numberAt (field command "context") "received_ms", content⟩ =
      ⟨FvapiSpec.StoreServe.actorAt (FvapiSpec.Store.field (FvapiSpec.Store.field command
          "context") "actor"),
        FvapiSpec.Store.numberAt (FvapiSpec.Store.field command "context") "received_ms",
        content⟩ := by
    rw [ServeRead.actor_same, Formats.field_equal, Formats.field_equal,
      Formats.number_equal]
    rfl
  rw [context] at written
  rw [written, exact]
  rfl

/-- What a submission is checked for. -/
theorem whole_secures {session : SessionOf Held}
    (exact : LiveExact hash root.data.observe root.live root.reference)
    (rooted : session.state.root = some root) (is : whole hash root objects command = true)
    (reference : FvapiSpec.Store.ObjectRef) (names : Names command objects reference) :
    Secured hash session command objects reference := by
  obtain ⟨own, rfl, inside⟩ := names_named names
  unfold whole at is
  have passed := List.all_eq_true.mp is own inside
  dsimp only at passed
  rcases Bool.or_eq_true_iff.mp passed with passed | passed
  · rcases Bool.or_eq_true_iff.mp passed with own' | kept
    · refine .inl ?_
      rw [← Formats.key_of_object, Formats.key_roundtrip_prod]
      have folded := LiveUse.foldl_insert_contains (objects.map Prod.fst) {} (objectKey own)
      rw [List.foldl_map] at folded
      rw [folded] at own'
      simpa using own'
    · obtain ⟨lasts, kept⟩ := Bool.and_eq_true_iff.mp kept
      cases found : root.live.find? (objectKey own) with
      | none => rw [found] at kept; cases kept
      | some entry =>
      rw [found] at kept
      have same : entry.ref = own := by simpa using kept
      refine .inr (.inl ⟨root, rooted, live_reached exact found same, ?_⟩)
      rintro record isRecord inside
      cases own with
      | blob blob => cases isRecord
      | record own =>
        cases isRecord
        unfold Fvapi.Store.Session.passing at lasts
        obtain ⟨kind, digest, bytes⟩ := own
        cases kind <;> first
          | (simp [Convert.record, Convert.kind] at inside; done)
          | (simp at lasts; done)
  · split at passed
    · next bytes seen => exact .inr (.inr (audit_own seen (by simpa using passed)))
    · cases passed

end FvapiProof.Store.ServeWhole
