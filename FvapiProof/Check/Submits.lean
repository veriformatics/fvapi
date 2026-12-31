import FvapiProof.Check.Certify
import FvapiProof.Check.Record
import FvapiProof.Check.Text
import FvapiProof.StoreNative.ReadRoot

/-! What a check gives the store + what it tells with it, over roots that a store has shown
(contract `docs/contracts/U10-check.md` E2-E4, F1). -/
namespace FvapiProof.Check

open Fvapi.Check
open Fvapi.Json (Value)
open Fvapi.Serve.Checking (drafted madeBy)
open Fvapi.Store (SealedRoot)
open Fvapi.Store.Session (Source)
open FvapiSpec.Check
open FvapiSpec.Store hiding Event
open FvapiSpec.Store.Formats (Convert.hash)
open FvapiSpec.StoreModel (toEntry toState)
open FvapiSpec.StoreReads (Ground Shown)
open FvapiProof.Lookup.Record (based entry_kept)
open FvapiProof.Store (ReadRoot.stood ReadRoot.represented)

variable {hash : Fvapi.Store.Hash} {dir : Fvapi.Sys.Files.RootPath} {limits : Fvapi.Store.Limits}
  {engine : String} {ask : Ask} {root seen : SealedRoot}

/-- A certificate's name has its place in a reference. -/
theorem named_small {sha256 : String} (hex : Hex 64 sha256) : (named sha256).size ≤ maxNumber := by
  have most : Fvapi.Json.printSize (jsonObject _) ≤ _ := Lookup.Sizes.object_size
    (given := [("export_sha256", .str sha256), ("format", .str "fvapi.certificate.v1")])
    ["export_sha256", "format"] rfl (by decide)
  have name := Lookup.Sizes.hex_size hex
  have format : Fvapi.Json.printSize (.str "fvapi.certificate.v1") = 22 := by
    rw [Json.Size.printSize_canonical]; decide
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at most
  have same : (named sha256).size = Fvapi.Json.printSize (jsonObject [("export_sha256",
      .str sha256), ("format", .str "fvapi.certificate.v1")]) := by
    rw [Json.Size.printSize_eq, text_is]
    rfl
  have limit : maxNumber = 9007199254740991 := rfl
  omega

theorem known_hex {tried : Option Tried} {known : Known} (is : KnownBy tried known) :
    ∀ sha256, known = .certificate sha256 → Hex 64 sha256 := by
  intro sha256 same
  cases is with
  | certificate _ _ hex =>
    cases same
    exact hex
  | nothing | refused | unsettled => cases same

theorem known_small {tried : Option Tried} {known : Known} (is : KnownBy tried known) :
    ∀ sha256, known = .certificate sha256 → (named sha256).size ≤ maxNumber :=
  fun sha256 same => named_small (known_hex is sha256 same)

theorem shown_meets (ground : Ground hash dir limits engine) (shown : Shown hash dir root) :
    Meets (toState root.state) ask (told (look root ask)) := by
  have stood := ReadRoot.stood ground shown
  exact look_meets stood.installed.toRootInv
    (ReadRoot.represented stood ground.limits).2.1.1 ask

theorem refusing_submits (ground : Ground hash dir limits engine) (proper : Proper hash ask)
    (shown : Shown hash dir root) {why : Fvapi.Wire.Failure} {sources : List Source}
    {command : Value} (is : refusing ask why root = .ok (sources, command)) (budget : Nat)
    (before : List Event) :
    Submits hash budget ask before root sources command (Fvapi.Serve.refusal .check why) := by
  have meets := shown_meets (ask := ask) ground shown
  rw [refusing] at is
  split at is
  · rename_i again found
    split at is
    · rename_i same
      cases is
      cases same
      rw [found] at meets
      have lacks := meets_lacks meets
      obtain ⟨detail, short, told⟩ := refusal_told lacks
      rw [told]
      exact .refusal meets short (refusal_stands (proper_context ground.digest proper).1
        (based (ReadRoot.represented (ReadRoot.stood ground shown) ground.limits).2.1.1) lacks)
    · cases is
  · cases is

theorem reply_is {entry : Fvapi.Store.Entry} {made : Made} : Fvapi.Check.reply hash ask entry made =
    FvapiSpec.Check.reply hash ask (toEntry entry) made := by
  obtain ⟨verdict, output, known⟩ := made
  unfold Fvapi.Check.reply FvapiSpec.Check.reply
  rw [Lookup.Reply.bundle_is]
  simp only [← FvapiProof.Store.Formats.field_equal]
  cases verdict <;> cases known <;> rfl

theorem settling_submits (ground : Ground hash dir limits engine) (proper : Proper hash ask)
    (shown : Shown hash dir root) (shown' : Shown hash dir seen) {entry : Fvapi.Store.Entry}
    {made : Made} {draft : Draft} {charge budget : Nat}
    (drawn : drafted hash ask entry made seen = .ok (draft, charge)) {sources : List Source}
    {command : Value} (is : settling ask entry draft root = .ok (sources, command))
    {before : List Event} (brought : Brought budget ask before (toEntry entry) made)
    (inside : .looked seen ∈ before) :
    Submits hash budget ask before root sources command
      (200, Fvapi.Check.reply hash ask entry made) := by
  have stood := ReadRoot.stood ground shown
  have rep := ReadRoot.represented stood ground.limits
  have stood' := ReadRoot.stood ground shown'
  have rep' := ReadRoot.represented stood' ground.limits
  have meets := shown_meets (ask := ask) ground shown
  have meets' := shown_meets (ask := ask) ground shown'
  rw [drafted] at drawn
  split at drawn
  · rename_i has
    obtain ⟨draft', made_, same⟩ := FvapiProof.Store.TierB.bind_eq_ok drawn
    cases same
    obtain ⟨_, found'⟩ := stands_iff.mp has
    rw [settling] at is
    split at is
    · rename_i has
      cases is
      obtain ⟨_, found⟩ := stands_iff.mp has
      rw [found] at meets
      rw [found'] at meets'
      obtain ⟨among, there⟩ : toEntry entry ∈ (toState root.state).entries ∧
          (member (toEntry entry).payload "checker").isSome := by
        cases meets with
        | found among _ _ there _ => exact ⟨among, there⟩
      have among' : toEntry entry ∈ (toState seen.state).entries := by
        cases meets' with
        | found among _ _ _ _ => exact among
      obtain ⟨ended, line, tried, worked, fine, says, small, known⟩ := brought
      obtain ⟨receipt, wrote, sources_, over⟩ := draft_is made_
      obtain ⟨valid, offered, offers⟩ := answer_offers rep' ground.digest proper among'
        (known_small known) wrote
      obtain ⟨id, held, -⟩ := entry_kept rep among
      rw [sources_, over, reply_is]
      exact .answer meets ⟨ended, line, tried, worked, fine, says, small, known⟩ inside (offers _)
        (answer_stands ground.digest proper (based rep.2.1.1) id held there small
          (known_small known) rfl valid)
    · cases is
  · cases drawn

end FvapiProof.Check
