import FvapiProof.Store.Members
import FvapiProof.StoreNative.ServeClaims
import FvapiSelf.StoreNative

/-! What the readers of a store are shown (contract `docs/contracts/U4B-native.md` § 4, O7
*Readers*): a root of a history as the reads take it (`Served`), a view of it, its objects. -/
open private Fvapi.Store.viewCharge from Fvapi.Store.Read

namespace FvapiProof.Store.ReadRoot

open Fvapi.Store
open FvapiSpec.Store.Formats
open FvapiSpec.StoreModel (toState toAddress toBytes toDigest toLimits)
open FvapiSpec.StoreReads (Ground ObjectTold Shown Viewed viewBytes)
open FvapiSpec.StoreHistory (readable)
open FvapiProof.Store.CrashClosure (walk_reaches)
open FvapiProof.Store.LivePin (frozenReads pinRoot pin_holds)
open FvapiProof.Store.Members (Served)
open FvapiProof.Store.WriterInstalled (Installed)

variable {hash : Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Limits} {engine : String}
  {root : SealedRoot} {pin : ReadPin}

/-- A root as a process at rest has it in hand. -/
structure Stood (hash : Hash) (root : SealedRoot) : Prop where
  installed : Installed hash root
  slim : root.resident = root

theorem stood (ground : Ground hash dir limits engine) (shown : Shown hash dir root) :
    Stood hash root := by
  obtain ⟨w, p, reached, is, rest, rooted⟩ := shown
  obtain ⟨parent, holds⟩ := CrashHistory.reachable_holds ground.digest ground.name reached
  obtain ⟨-, own, seated, trim⟩ := ServeClaims.resting holds is rest
  cases rooted.symm.trans seated.rooted
  exact ⟨seated.installed, trim.slim⟩

/-- A record's payload was decoded from its canonical text: its keys ascend. -/
theorem world_ascends (data : CandidateData) (ref : AnyRecordRef) (payload : Fvapi.Json.Value)
    (found : data.world.records ref = some payload) :
    FvapiSpec.Json.keysAscend payload = true := by
  change Option.bind _ (fun bytes => (decodeRecord ref.kind bytes).toOption) = some payload
    at found
  obtain ⟨bytes, -, decoded⟩ := Option.bind_eq_some_iff.mp found
  cases result : decodeRecord ref.kind bytes with
  | error error => rw [result] at decoded; cases decoded
  | ok actual =>
    rw [result] at decoded
    cases decoded
    have outcome := (FvapiProof.Store.Formats.decode_record_exact ref.kind (toBytes bytes)
      (.ok payload)).mp (by rw [FvapiSpec.StoreModel.bytesRoundTrip, result]; rfl)
    cases outcome with
    | @ok v generic _ _ =>
      have ordered := generic.2.1.2.2.2
      unfold FvapiSpec.Store.field
      cases located : FvapiSpec.Store.member v "payload" with
      | none => rfl
      | some inner =>
        exact FvapiProof.Store.Startup.member_keys_ascend v inner "payload" ordered located

section Stands

variable (stood : Stood hash root)
include stood

/-- It holds its own objects alone. -/
theorem data_slim : root.data.over root.live.backing = root.data :=
  congrArg SealedRoot.data stood.slim

theorem generation_kind : root.reference.kind = .generation := stood.installed.recorded.selected.1

theorem pinned_data : (pinRoot root).data = root.data := data_slim stood

theorem represented (valid : limits.Valid) :
    FvapiSpec.Store.Representation (Convert.hash hash) (readable limits) (toState root.state)
      (toAddress root.data.address) (Convert.world root.data.world)
      ⟨toDigest root.reference.digest, root.reference.bytes⟩ := by
  have valid : (toLimits limits).Valid := valid
  have means := stood.installed.represents_ceilings valid
  rw [← SnapshotCollections.to_address_model] at means
  exact means

/-- What the reviewed reads ask of a root. -/
theorem served (valid : limits.Valid) : Served (Convert.hash hash) (pinRoot root) :=
  ⟨⟨readable limits, _, by rw [pinned_data stood]; exact represented stood valid⟩,
    F2History.world_admissible _, world_ascends _, stood.installed.rows⟩

/-- An object is read exactly where records lead to its name, then as it is stored. -/
theorem object_told {id : String} {charge : Nat} (reference : ObjectRef) :
    ObjectTold (Convert.hash hash) root reference
      (readSelectedObject hash ⟨id, engine, pinRoot root, charge⟩ reference) := by
  have exact := stood.installed.live
  have top : ([.record ⟨.generation, toDigest root.reference.digest, root.reference.bytes⟩] :
      List FvapiSpec.Store.ObjectRef) = [Convert.object (.record root.reference)] := by
    simp only [Convert.object, Convert.record, generation_kind stood]
    rfl
  have law := FvapiProof.Store.WriterLogical.data_source_world root.data
  have holds : (pinRoot root).data.holds = (frozenReads hash root).contains := pin_holds exact
  have key := (walk_reaches exact).1 (objectKey reference)
  have same : ∀ other, Convert.keyBack (FvapiSpec.Store.objectKey other) = objectKey reference ↔
      FvapiSpec.Store.objectKey other = FvapiSpec.Store.objectKey (Convert.object reference) :=
    fun other => by
      rw [← FvapiProof.Store.Formats.key_of_object]
      exact ⟨fun is => by rw [← is, FvapiProof.Store.Formats.key_roundtrip_spec],
        fun is => by rw [is, FvapiProof.Store.Formats.key_roundtrip_prod]⟩
  have form := FvapiProof.Store.Formats.object_valid (Convert.object reference)
  rw [FvapiProof.Store.Formats.object_roundtrip_prod] at form
  unfold readSelectedObject selectedReadPermissionBy
  dsimp only
  rw [holds, pinned_data stood]
  by_cases valid : reference.Valid
  · cases held : (frozenReads hash root).contains (objectKey reference) with
    | false =>
      simp only [valid, not_true_eq_false, ↓reduceIte, Bool.not_false, bind, Except.bind,
        Except.mapError]
      refine .foreign (form.mp valid) fun other reached is => ?_
      rw [top] at reached
      have inside := key.mpr ⟨other, reached, (same other).mpr is⟩
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at held
      exact held inside
    | true =>
      rw [List.contains_iff_mem] at held
      obtain ⟨other, reached, is⟩ := key.mp held
      obtain ⟨-, bytes, present, -⟩ := (walk_reaches exact).2 other reached
      have source := present
      rw [law.bytes, is] at source
      cases seen : root.data.observe (objectKey reference) with
      | bytes own =>
        rw [seen] at source
        cases source
        have relation := (FvapiProof.Store.Formats.read_object_exact (Convert.hash hash)
          (Convert.object reference) (.bytes (toBytes own)) _).mp rfl
        have told := ObjectTold.read (reference := reference) (top ▸ reached) ((same other).mp is)
          present relation
        have read : Convert.read (Convert.hash hash) (Convert.object reference)
            (.bytes (toBytes own)) =
            ((readObject hash reference (.bytes own)).mapError Convert.error).map Convert.value :=
              by
          unfold Convert.read
          rw [FvapiProof.Store.Formats.object_roundtrip_prod]
          rfl
        rw [read] at told
        cases found : readObject hash reference (.bytes own) with
        | error error =>
          rw [found] at told
          simpa [valid, bind, Except.bind, Except.mapError, Except.map, found] using told
        | ok value =>
          rw [found] at told
          simpa [valid, bind, Except.bind, Except.mapError, Except.map, found, pure,
            Except.pure] using told
      | _ => rw [seen] at source; cases source
  · simp only [valid, not_false_eq_true, ↓reduceIte, bind, Except.bind, Except.mapError]
    exact .malformed fun valid' => valid (form.mpr valid')

end Stands

theorem charge_is (root : SealedRoot) :
    Fvapi.Store.viewCharge root root.live.bytes root.live.objects = viewBytes root := by
  unfold Fvapi.Store.viewCharge viewBytes toState
  simp [Hist.length_eq]

/-- What a hold makes of the views when it binds one: the new one, behind all others. -/
theorem bind_made {before after : ReadState} {id : String}
    (bound : bindPin limits before engine id root = .ok after) :
    FvapiSpec.Store.Hex 32 id ∧ id ∉ before.released ∧ (∀ pin ∈ before.pins, pin.id ≠ id) ∧
      after = { before with
        pins := before.pins ++ [⟨id, engine, pinRoot root, viewBytes root⟩] } := by
  unfold bindPin at bound
  by_cases guard : ¬ Hex 32 id ∨ id ∈ before.released ∨
      before.pins.any (fun pin => pin.id == id)
  · simp only [guard, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      reduceCtorEq] at bound
  simp only [guard, ↓reduceIte] at bound
  simp only [not_or, Decidable.not_not, List.any_eq_true, beq_iff_eq, not_exists, not_and] at guard
  split at bound
  · simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at bound
  · simp only [pure, Except.pure, Except.ok.injEq] at bound
    subst bound
    refine ⟨guard.1, guard.2.1, guard.2.2, ?_⟩
    rw [← charge_is]
    rfl

/-- A view = the root as it was shown, charged for what it keeps. -/
theorem viewed (is : Viewed limits engine (Shown hash dir) root pin) : Shown hash dir root ∧
    ∃ number, pin = ⟨fixedHex number, engine, pinRoot root, viewBytes root⟩ := by
  obtain ⟨shown, before, after, number, ran⟩ := is
  refine ⟨shown, number, ?_⟩
  unfold ReadState.view at ran
  dsimp only at ran
  obtain ⟨reads, bound, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨found, read, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  cases ran
  obtain ⟨-, fresh, unused, rfl⟩ := bind_made bound
  unfold readPin at read
  simp only [fresh, ↓reduceIte] at read
  rw [List.find?_append, List.find?_eq_none.mpr fun pin inside => by simpa using unused pin inside]
    at read
  simpa using read.symm

/-- Of a view `FvapiSelf.StoreNative.Views` claims. -/
theorem views : FvapiSelf.StoreNative.Views := by
  intro hash dir limits engine root pin ground is
  obtain ⟨shown, number, rfl⟩ := viewed is
  have stood := stood ground shown
  refine ⟨rfl, rfl, congrArg CandidateData.address (pinned_data stood),
    congrArg CandidateData.observe (pinned_data stood), rfl, object_told stood⟩

end FvapiProof.Store.ReadRoot
