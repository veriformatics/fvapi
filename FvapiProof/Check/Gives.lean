import FvapiProof.Check.Record
import FvapiProof.Lookup.Gives
import FvapiSelf.Check

/-! Which bytes a name gives (contract `docs/contracts/U10-check.md` F3; claim `Gives`). -/
namespace FvapiProof.Check

open Fvapi.Check
open Fvapi.Serve.Giving (Beside give)
open Fvapi.Store (SealedRoot)
open FvapiSpec.Check
open FvapiSpec.StoreModel (chron toAnswer toEntryId toState)

variable {hash : Fvapi.Store.Hash}

theorem mem_chron {α : Type} {hist : Fvapi.Store.Hist α} {one : α} :
    one ∈ chron hist ↔ one ∈ hist.newest := by
  simp [chron]

theorem owns_iff {state : Fvapi.Store.State} {caller sha256 : String} :
    owns hash state caller sha256 = true ↔ Owns hash (toState state) caller sha256 := by
  have record : FvapiSpec.StoreModel.toBlobRef (blobOf hash (certificateRecord sha256)) =
      ref hash (named sha256) := by
    rw [certificateRecord, text_is]
    rfl
  unfold owns
  dsimp only
  rw [List.any_eq_true]
  constructor
  · rintro ⟨answer, inside, is⟩
    obtain ⟨same, is⟩ := Bool.and_eq_true_iff.mp is
    split at is
    · rename_i entry spec input output accept full named result
      refine ⟨toAnswer answer, List.mem_map_of_mem (mem_chron.mpr inside), eq_of_beq same,
        toEntryId entry, spec, FvapiSpec.StoreModel.toBlobRef input,
        FvapiSpec.StoreModel.toBlobRef output, accept, full, ?_⟩
      show FvapiSpec.StoreModel.toAnswerResult answer.result = _
      rw [result, eq_of_beq is, ← record]
      rfl
    · cases is
  · rintro ⟨answer, inside, same, entry, spec, input, output, accept, full, is⟩
    obtain ⟨held, among, rfl⟩ := List.mem_map.mp inside
    refine ⟨held, mem_chron.mp among, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr same, ?_⟩⟩
    replace is : FvapiSpec.StoreModel.toAnswerResult held.result = _ := is
    rw [← record] at is
    have back := congrArg FvapiSpec.StoreModel.fromAnswerResult is
    rw [FvapiSpec.StoreModel.answerResultRoundTrip] at back
    rw [back]
    show (FvapiSpec.StoreModel.fromBlobRef (FvapiSpec.StoreModel.toBlobRef (blobOf hash
      (certificateRecord sha256))) == blobOf hash (certificateRecord sha256)) = true
    rw [FvapiSpec.StoreModel.blobRefRoundTrip]
    exact beq_self_eq_true _

section

variable {root : SealedRoot} {files : Beside → String → Option Nat → Except String ByteArray}
  {caller archive : String}

/-- The bytes under the name itself. -/
theorem give_whole : Id.run (give hash (shelved (.ok root) files) caller archive none) =
    match Fvapi.Lookup.SealedRoot.archive? root archive with
    | some bytes => .object bytes
    | none => if owns hash root.state caller archive then
        match files .certificate archive none with
        | .error why => .failed (Fvapi.Serve.Giving.damaged "certificate" why) false
        | .ok bytes => if (hash bytes).hex = archive then .object bytes
          else .failed (Fvapi.Serve.Giving.damaged "certificate" "digest") false
      else .nothing := by
  cases found : Fvapi.Lookup.SealedRoot.archive? root archive with
  | some bytes =>
    simp only [give, shelved, Except.map, found]
    rfl
  | none =>
    cases own : owns hash root.state caller archive with
    | false =>
      simp only [give, shelved, Except.map, found, own]
      rfl
    | true =>
      cases there : files .certificate archive none with
      | error why =>
        simp only [give, shelved, Except.map, found, own, there]
        rfl
      | ok bytes =>
        simp only [give, shelved, Except.map, found, own, there]
        change Id.run (if _ then _ else _) = if _ then _ else _
        split <;> rfl

/-- A piece of it. -/
theorem give_piece {piece : String} :
    Id.run (give hash (shelved (.ok root) files) caller archive (some piece)) =
      match Fvapi.Lookup.SealedRoot.piece hash root archive piece with
      | .missing => .nothing
      | .damaged => .failed (Fvapi.Serve.Giving.damaged "archive" "form") false
      | .found size => match files .piece piece (some size) with
        | .error why => .failed (Fvapi.Serve.Giving.damaged "piece" why) false
        | .ok bytes => .object bytes := by
  cases found : Fvapi.Lookup.SealedRoot.piece hash root archive piece with
  | missing | damaged =>
    simp only [give, shelved, Except.map, found]
    rfl
  | found size =>
    simp only [give, shelved, Except.map, found]
    change Id.run (match files .piece piece (some size) with
      | .error why => pure _
      | .ok bytes => pure _) = _
    cases files .piece piece (some size) <;> rfl

/-- What is known of a piece is known once. -/
theorem piece_once {stored : Option ByteArray} {piece : String} {one two : Fvapi.Lookup.Piece}
    (first : FvapiSpec.Lookup.PieceKnown (fun bytes => (hash bytes).hex) stored piece one)
    (second : FvapiSpec.Lookup.PieceKnown (fun bytes => (hash bytes).hex) stored piece two)
    (missing : two = .missing) : one = .missing := by
  have same {bytes : ByteArray} {a b : Fvapi.Bundle.Bundle}
      (one : FvapiSpec.Lookup.Packs (fun bytes => (hash bytes).hex) bytes a)
      (two : FvapiSpec.Lookup.Packs (fun bytes => (hash bytes).hex) bytes b) : a = b := by
    have exact_ := FvapiProof.Bundle.Claims.bundles (fun bytes => (hash bytes).hex) bytes
    exact Except.ok.inj (((exact_ a).mpr one).symm.trans ((exact_ b).mpr two))
  cases first with
  | noArchive | unnamed => rfl
  | damaged is never => cases second with
    | noArchive none_ =>
      rw [is] at none_
      cases none_
    | unnamed there packs =>
      rw [is] at there
      cases there
      exact absurd packs (never _)
    | damaged | found => cases missing
  | found is packs inside place => cases second with
    | noArchive none_ =>
      rw [is] at none_
      cases none_
    | unnamed there packs' none_ =>
      rw [is] at there
      cases there
      cases same packs packs'
      exact absurd (List.mem_of_getElem? place) (none_ _ inside)
    | damaged | found => cases missing

end

/-- The word for a damaged object is where the wire looks for it. -/
theorem damaged_tag (what why : String) :
    FvapiSpec.Store.textAt (Fvapi.Serve.Giving.damaged what why) "tag" = "damaged" := by
  have same : ∀ value : Fvapi.Json.Value, FvapiSpec.Store.member value "tag" = value.get? "tag" :=
    fun value => by cases value <;> rfl
  rw [FvapiSpec.Store.textAt, same, Fvapi.Serve.Giving.damaged, FvapiProof.Bundle.get_object]
  rfl

theorem gives : FvapiSelf.Check.Gives := by
  intro hash dir limits engine root files caller archive ground shown
  obtain ⟨known, pieces⟩ := FvapiProof.Lookup.Gives.gives hash dir limits engine root ground shown
  refine ⟨Fvapi.Lookup.SealedRoot.archive? root archive, known archive, fun bytes => ?_, ?_,
    fun piece => ⟨?_, _, pieces archive piece, fun bytes => ?_⟩, fun piece => ?_⟩
  · dsimp only
    rw [give_whole, ← owns_iff]
    split
    · rename_i found
      rw [found]
      simp
    · rename_i none_
      rw [none_]
      split
      · rename_i own
        split
        · rename_i there
          simp [there]
        · rename_i found there
          split
          · rename_i same
            simp only [Fvapi.Serve.Outcome.object.injEq, there, own, reduceCtorEq, true_and,
              false_or, Except.ok.injEq]
            exact ⟨fun is => is ▸ ⟨rfl, same⟩, fun is => is.1⟩
          · rename_i other
            simp only [reduceCtorEq, there, own, true_and, false_or, Except.ok.injEq, false_iff]
            exact fun is => other (is.1.symm ▸ is.2)
      · rename_i no
        simp [no]
  · dsimp only
    rw [give_whole, ← owns_iff]
    split
    · rename_i found
      rw [found]
      exact ⟨nofun, nofun⟩
    · rename_i none_
      rw [none_]
      split
      · rename_i own
        refine ⟨fun bad => ?_, fun ⟨_, no⟩ => absurd own no⟩
        split at bad
        · cases bad
        · split at bad <;> cases bad
      · rename_i no
        exact ⟨fun _ => ⟨rfl, no⟩, fun _ => rfl⟩
  · dsimp only
    rw [give_piece]
    have piece_ := pieces archive piece
    split
    · rename_i found
      rw [found] at piece_
      exact ⟨fun _ => piece_, fun _ => rfl⟩
    · rename_i found
      rw [found] at piece_
      exact ⟨nofun, fun other => by cases piece_once piece_ other rfl⟩
    · rename_i size found
      rw [found] at piece_
      refine ⟨fun bad => ?_, fun other => ?_⟩
      · split at bad <;> cases bad
      · cases piece_once piece_ other rfl
  · dsimp only
    rw [give_piece]
    generalize Fvapi.Lookup.SealedRoot.piece hash root archive piece = known
    cases known with
    | missing | damaged => exact ⟨nofun, fun ⟨_, bad, _⟩ => by cases bad⟩
    | found size =>
      dsimp only
      split
      · rename_i there
        refine ⟨nofun, fun ⟨_, is, found⟩ => ?_⟩
        cases is
        cases there.symm.trans found
      · rename_i there
        refine ⟨fun is => ?_, fun ⟨_, is, found⟩ => ?_⟩
        · cases is
          exact ⟨_, rfl, there⟩
        · cases is
          cases there.symm.trans found
          rfl
  · dsimp only
    cases piece with
    | none =>
      rw [give_whole]
      split
      · exact .inl ⟨_, rfl⟩
      · split
        · split
          · exact .inr (.inr ⟨_, rfl, damaged_tag _ _⟩)
          · split
            · exact .inl ⟨_, rfl⟩
            · exact .inr (.inr ⟨_, rfl, damaged_tag _ _⟩)
        · exact .inr (.inl rfl)
    | some piece =>
      rw [give_piece]
      split
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨_, rfl, damaged_tag _ _⟩)
      · split
        · exact .inr (.inr ⟨_, rfl, damaged_tag _ _⟩)
        · exact .inl ⟨_, rfl⟩

end FvapiProof.Check
