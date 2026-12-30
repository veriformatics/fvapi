import FvapiProof.Bundle.Manifest
import FvapiProof.Lookup.Catalog

/-! Which bytes of a bundle there are to give (contract `docs/contracts/U8-bundles.md` C1). -/
namespace FvapiProof.Lookup.Gives

open Fvapi.Json (Value)
open Fvapi.Store (SealedRoot)
open FvapiSpec.Lookup FvapiSpec.Store FvapiSpec.Store.Formats FvapiSpec.StoreServe
open FvapiSpec.StoreModel (toBytes toEntry toState)
open FvapiProof.Lookup.Record
open FvapiProof.Store

/-! ## The archive of an entry -/

theorem blob_reference {value : Value} (shape : Denotes blobSchema value) :
    objectRefOf value = some (.blob (blobAt value)) := by
  have first := has shape (List.mem_of_getElem? (i := 0) rfl)
  have second := has shape (List.mem_of_getElem? (i := 1) rfl)
  obtain ⟨text, isText, -⟩ := hash_text first.2
  obtain ⟨n, isNumber, -⟩ := number_value second.2
  have other : member value "kind" = none := by
    cases value with
    | null | bool _ | int _ | str _ | arr _ => cases shape
    | obj members =>
      obtain ⟨_, keys, _⟩ := shape
      simp only [member, Option.map_eq_none_iff, List.find?_eq_none]
      intro pair inside same
      have named : pair.1 = "kind" := by simpa using same
      have known := keys pair inside
      rw [named] at known
      exact absurd known (by decide)
  rw [objectRefOf, first.1, second.1, other, isText, isNumber]
  simp only [blobAt, text_back isText, number_back isNumber]

section Stored

variable {hash : Hash} {limits : Limits} {S : State} {A : AddressMap} {W : World}
  {r : RecordRef .generation}

/-- It lies in the store under its name, as long as the entry says. -/
theorem archive_stored (rep : Representation hash limits S A W r) {entry : Entry}
    (inside : entry ∈ S.entries) :
    field (archived entry) "bytes" = .int (blobAt (archived entry)).bytes ∧
      Stored hash W (.blob (blobAt (archived entry))) := by
  obtain ⟨-, admissible, -⟩ := entry_kept rep inside
  have shape : Denotes blobSchema (archived entry) :=
    (has admissible.1 (List.mem_of_getElem? (i := 12) rfl)).2
  obtain ⟨n, isNumber, -⟩ := number_value (has shape (List.mem_of_getElem? (i := 1) rfl)).2
  have reached := SnapshotLocal.roots_reachable rep (.entry entry.identity)
    (rep.2.1.1.2.2.1.2.2.1.subset (SnapshotCollections.entry_logical inside))
  have there := SnapshotLocal.within_ref (SnapshotLocal.within_payload_field reached
    (Catalog.entry_record rep inside) (SnapshotLocal.payload_plain admissible)
    (name := "archive") (by decide)) (blob_reference shape)
  obtain ⟨_, _, members, stored, _⟩ := rep.2.2.2.2.1
  refine ⟨?_, stored _ ((members _).mpr there)⟩
  rw [isNumber, blobAt, number_back isNumber]
  rfl

end Stored

variable {hash : Fvapi.Store.Hash} {limits : Fvapi.Store.Limits} {root : SealedRoot}

theorem archive_observed (stood : ReadRoot.Stood hash root) (valid : limits.Valid)
    {entry : Entry} (inside : entry ∈ (toState root.state).entries) :
    ∃ bytes, root.data.observe ⟨.blob, ⟨textAt (archived entry) "sha256"⟩⟩ = .bytes bytes ∧
      (hash bytes).hex = textAt (archived entry) "sha256" ∧
      field (archived entry) "bytes" = .int bytes.size ∧
      (Convert.world root.data.world).bytes
        (.blob ⟨⟨textAt (archived entry) "sha256"⟩, bytes.size⟩) = some bytes.data.toList := by
  obtain ⟨said, -, octets, held, long, named, -⟩ :=
    archive_stored (ReadRoot.represented stood valid) inside
  have kept := held
  rw [(WriterLogical.data_source_world root.data).bytes] at held
  change (match Convert.source
      (root.data.observe ⟨.blob, ⟨textAt (archived entry) "sha256"⟩⟩) with
    | .bytes bytes => some bytes
    | _ => none) = some octets at held
  cases seen : root.data.observe ⟨.blob, ⟨textAt (archived entry) "sha256"⟩⟩ with
  | bytes own =>
    rw [seen] at held
    cases held
    have ref : blobAt (archived entry) = ⟨⟨textAt (archived entry) "sha256"⟩, own.size⟩ := by
      rw [FvapiProof.Bytes.size_toList]
      exact congrArg (BlobRef.mk ⟨textAt (archived entry) "sha256"⟩) long.symm
    refine ⟨own, rfl, ?_, ?_, ref ▸ kept⟩
    · have same := congrArg Digest.hex named
      rwa [Convert.hash, FvapiSpec.StoreModel.bytesRoundTrip] at same
    · rw [said, FvapiProof.Bytes.size_toList]
      exact congrArg (fun size : Nat => Value.int size) long.symm
  | _ => rw [seen] at held; cases held

theorem has_archive (root : SealedRoot) (sha256 : String) :
    root.state.entries.any (fun entry => Fvapi.Store.textAt
        (Fvapi.Store.field entry.payload "archive") "sha256" == sha256) = true ↔
      ∃ entry ∈ (toState root.state).entries, textAt (archived entry) "sha256" = sha256 := by
  rw [Hist.any_eq, List.any_eq_true]
  simp only [beq_iff_eq, ← Formats.text_equal, ← Formats.field_equal]
  constructor
  · rintro ⟨entry, inside, is⟩
    exact ⟨toEntry entry, List.mem_map_of_mem inside, is⟩
  · rintro ⟨entry, inside, is⟩
    obtain ⟨held, among, rfl⟩ := List.mem_map.mp inside
    exact ⟨held, among, is⟩

/-! ## A piece of it -/

theorem size_none {manifest : Fvapi.Bundle.Manifest} {sha256 : String}
    (none_ : Fvapi.Bundle.Manifest.pieceSize? manifest sha256 = none) :
    ∀ each ∈ manifest.exports, sha256 ∉ each.pieces := by
  intro each inside
  have own := List.findSome?_eq_none_iff.mp none_ each inside
  rwa [Option.map_eq_none_iff, List.idxOf?_eq_none_iff] at own

theorem size_some {manifest : Fvapi.Bundle.Manifest} {sha256 : String} {size : Nat}
    (some_ : Fvapi.Bundle.Manifest.pieceSize? manifest sha256 = some size) :
    ∃ each ∈ manifest.exports, ∃ place, each.pieces[place]? = some sha256 ∧
      FvapiSpec.Bundle.sizeAt each place = size := by
  obtain ⟨each, inside, own⟩ := List.exists_of_findSome?_eq_some some_
  obtain ⟨place, first, is⟩ := Option.map_eq_some_iff.mp own
  obtain ⟨short, same, -⟩ := List.idxOf?_eq_some_iff.mp first
  exact ⟨each, inside, place, by rw [List.getElem?_eq_getElem short, same], is⟩

theorem piece_known (hash : Fvapi.Store.Hash) (root : SealedRoot) (archive sha256 : String) :
    PieceKnown (fun bytes => (hash bytes).hex)
      (Fvapi.Lookup.SealedRoot.archive? root archive) sha256
      (Fvapi.Lookup.SealedRoot.piece hash root archive sha256) := by
  unfold Fvapi.Lookup.SealedRoot.piece
  cases Fvapi.Lookup.SealedRoot.archive? root archive with
  | none => exact .noArchive rfl
  | some bytes =>
    dsimp only
    have exact_ := FvapiProof.Bundle.Claims.bundles (fun bytes => (hash bytes).hex) bytes
    cases read : Fvapi.Bundle.read (fun bytes => (hash bytes).hex) bytes with
    | error cause =>
      refine .damaged rfl fun bundle packs => ?_
      rw [(exact_ bundle).mpr packs] at read
      cases read
    | ok bundle =>
      have packs := (exact_ bundle).mp read
      dsimp only
      cases size : Fvapi.Bundle.Manifest.pieceSize? bundle.manifest sha256 with
      | none => exact .unnamed rfl packs (size_none size)
      | some size =>
        obtain ⟨each, inside, place, is, rfl⟩ := size_some size
        exact .found rfl packs inside is

theorem gives : FvapiSelf.Lookup.Gives := by
  intro hash dir limits engine root ground shown
  have stood := ReadRoot.stood ground shown
  refine ⟨fun sha256 => ?_, piece_known hash root⟩
  unfold Fvapi.Lookup.SealedRoot.archive?
  by_cases has : ∃ entry ∈ (toState root.state).entries, textAt (archived entry) "sha256" = sha256
  · dsimp only
    rw [ite_eq_left ((has_archive root sha256).mpr has)]
    obtain ⟨entry, inside, rfl⟩ := has
    obtain ⟨bytes, seen, own, size, kept⟩ := archive_observed stood ground.limits inside
    rw [seen]
    dsimp only [ArchiveKnown]
    refine ⟨own, kept, ⟨entry, inside, rfl⟩, fun other among same => ?_⟩
    obtain ⟨bytes', seen', -, size', -⟩ := archive_observed stood ground.limits among
    rw [same, seen] at seen'
    cases seen'
    exact size'
  · dsimp only
    rw [ite_eq_right fun own => has ((has_archive root sha256).mp own)]
    exact fun entry inside is => has ⟨entry, inside, is⟩

end FvapiProof.Lookup.Gives
