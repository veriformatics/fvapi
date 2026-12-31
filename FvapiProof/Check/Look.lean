import FvapiProof.Lookup.Catalog
import FvapiSpec.Check.Answer

/-! What a root has for a check (contract `docs/contracts/U10-check.md` E2). -/
namespace FvapiProof.Check

open Fvapi.Check
open Fvapi.Store (SealedRoot)
open FvapiSpec.Check FvapiSpec.Store
open FvapiSpec.StoreModel (toEntry toState)
open FvapiProof.Lookup.Catalog (head_is revision_found)
open FvapiProof.Store.Formats (field_equal member_equal text_equal)

/-- What the program finds, as the reviewed text has it. -/
def told : Found → Except Fvapi.Wire.Failure Entry
  | .refused why => .error why
  | .checker entry _ => .ok (toEntry entry)

variable {hash : Fvapi.Store.Hash} {root : SealedRoot}

theorem look_meets (inv : FvapiProof.Store.G4Step.RootInv hash root)
    (valid : (toState root.state).Valid) (ask : Ask) :
    Meets (toState root.state) ask (told (look root ask)) := by
  have head := head_is inv
  have revision := revision_found inv valid
  rw [look]
  split
  · rename_i none_
    refine .noEntry fun entry inside is => ?_
    have some_ := (head entry.identity.id _).mpr ⟨rfl, entry, inside, rfl⟩
    rw [is, Option.filter_some, some_] at none_
    cases none_
  · rename_i id some_
    obtain ⟨is, there⟩ := Option.filter_eq_some_iff.mp some_
    obtain ⟨item, found⟩ := Option.isSome_iff_exists.mp there
    obtain ⟨-, other, among, rfl⟩ := (head id item).mp found
    split
    · rename_i none_
      refine .noRevision among is fun entry inside its same => ?_
      have hit := (revision other.identity.id (some ask.revision) entry).mpr
        ⟨inside, Option.some.inj (its.symm.trans is), same⟩
      rw [none_] at hit
      cases hit
    · rename_i entry some'
      obtain ⟨inside, same, number⟩ := (revision other.identity.id (some ask.revision)
        (toEntry entry)).mp (by rw [some']; rfl)
      have its : ask.id = some (toEntry entry).identity.id := by rw [is, same]
      split
      · rename_i none_
        exact .noChecker inside its number (by rw [member_equal]; exact none_)
      · rename_i own some_
        have there : member (toEntry entry).payload "checker" = some own := by
          rw [member_equal]
          exact some_
        have named : checker (toEntry entry) = own := by
          rw [checker, field, there]
          rfl
        split
        · rename_i spec
          exact .found inside its number (by rw [there]; rfl)
            (by rw [named, text_equal]; exact spec)
        · rename_i spec
          exact .otherChecker inside its number (by rw [there]; rfl)
            (by rw [named, text_equal]; exact spec)

/-- The checker's name is the entry's own word. -/
theorem look_names {ask : Ask} {entry : Fvapi.Store.Entry} {declaration : String}
    (is : look root ask = .checker entry declaration) :
    declaration = textAt (checker (toEntry entry)) "declaration" := by
  rw [look] at is
  split at is
  · cases is
  · split at is
    · cases is
    · split at is
      · cases is
      · rename_i own some_
        split at is
        · cases is
          have there : member (toEntry entry).payload "checker" = some own := by
            rw [member_equal]
            exact some_
          rw [checker, field, there, text_equal]
          rfl
        · cases is

theorem stands_iff {ask : Ask} {entry : Fvapi.Store.Entry} :
    stands ask entry root = true ↔ ∃ declaration, look root ask = .checker entry declaration := by
  rw [stands]
  split
  · rename_i again declaration is
    rw [is, decide_eq_true_eq]
    exact ⟨fun same => ⟨declaration, by rw [same]⟩, fun ⟨_, same⟩ => by cases same; rfl⟩
  · rename_i is
    rw [is]
    exact ⟨nofun, nofun⟩

/-! ## The same entry, or none, over two roots -/

theorem found_is {found : Option Fvapi.Store.Entry} {entry : Fvapi.Store.Entry} :
    found.map toEntry = some (toEntry entry) ↔ found = some entry := by
  constructor
  · intro is
    obtain ⟨other, rfl, same⟩ := Option.map_eq_some_iff.mp is
    rw [← FvapiSpec.StoreModel.entryRoundTrip other, same, FvapiSpec.StoreModel.entryRoundTrip]
  · rintro rfl
    rfl

/-- An entry that answers the question is the one that is found wherever it is. -/
theorem look_there (inv : FvapiProof.Store.G4Step.RootInv hash root)
    (valid : (toState root.state).Valid) {ask : Ask} {entry : Fvapi.Store.Entry} {state : State}
    (meets : Meets state ask (.ok (toEntry entry)))
    (inside : toEntry entry ∈ (toState root.state).entries) :
    ∃ declaration, look root ask = .checker entry declaration := by
  cases meets with
  | found _ its number has spec =>
    have some_ := (head_is inv (toEntry entry).identity.id _).mpr ⟨rfl, _, inside, rfl⟩
    have there := found_is.mp ((revision_found inv valid (toEntry entry).identity.id
      (some ask.revision) (toEntry entry)).mpr ⟨inside, rfl, number⟩)
    obtain ⟨own, named⟩ := Option.isSome_iff_exists.mp has
    rw [checker, field, named, text_equal] at spec
    rw [member_equal] at named
    refine ⟨Fvapi.Store.textAt own "declaration", ?_⟩
    simp only [look, its, Option.filter_some, some_, Option.isSome_some, ↓reduceIte, there]
    change (match Fvapi.Store.member entry.payload "checker" with
      | none => Found.refused .noChecker
      | some checker => if Fvapi.Store.textAt checker "spec_id" = ask.spec then
          .checker entry (Fvapi.Store.textAt checker "declaration")
        else .refused .checkerBindingMismatch) = _
    rw [show Fvapi.Store.member entry.payload "checker" = some own from named]
    exact ite_eq_left spec

/-- Two roots that have the same of the entry that is asked for answer the same. -/
theorem look_alike {other : SealedRoot} (inv : FvapiProof.Store.G4Step.RootInv hash root)
    (valid : (toState root.state).Valid) (inv' : FvapiProof.Store.G4Step.RootInv hash other)
    (valid' : (toState other.state).Valid) {ask : Ask}
    (same : ∀ entry : Entry, ask.id = some entry.identity.id →
      (entry ∈ (toState root.state).entries ↔ entry ∈ (toState other.state).entries)) :
    look root ask = look other ask := by
  cases is : ask.id with
  | none => simp only [look, is, Option.filter_none]
  | some id =>
    rw [is] at same
    have head : (root.chunks.entryHeads.find? [.text id]).isSome =
        (other.chunks.entryHeads.find? [.text id]).isSome := by
      rw [Bool.eq_iff_iff, Option.isSome_iff_exists, Option.isSome_iff_exists]
      constructor
      · rintro ⟨item, found⟩
        obtain ⟨-, entry, inside, its⟩ := (head_is inv id item).mp found
        exact ⟨_, (head_is inv' id _).mpr ⟨rfl, entry, (same entry (by rw [its])).mp inside, its⟩⟩
      · rintro ⟨item, found⟩
        obtain ⟨-, entry, inside, its⟩ := (head_is inv' id item).mp found
        exact ⟨_, (head_is inv id _).mpr ⟨rfl, entry, (same entry (by rw [its])).mpr inside, its⟩⟩
    have revision : Fvapi.Lookup.SealedRoot.revision? root id (some ask.revision) =
        Fvapi.Lookup.SealedRoot.revision? other id (some ask.revision) := by
      refine Option.ext fun entry => ?_
      rw [← found_is, ← found_is, revision_found inv valid, revision_found inv' valid']
      exact ⟨fun ⟨inside, its, number⟩ => ⟨(same _ (by rw [its])).mp inside, its, number⟩,
        fun ⟨inside, its, number⟩ => ⟨(same _ (by rw [its])).mpr inside, its, number⟩⟩
    simp only [look, is, Option.filter_some, head]
    split
    · rfl
    · rename_i id' some_
      split at some_
      · cases some_
        rw [revision]
      · cases some_

end FvapiProof.Check
