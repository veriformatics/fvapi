import FvapiProof.Store.SnapshotReadRecord

open private Fvapi.Store.logicalSnapshot from Fvapi.Store.Read

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.StoreModel FvapiProof.Store.Formats

theorem relatedMapLeft {α β γ : Type} (relation : β → γ → Prop) (convert : α → β)
    (left : List α) (right : List γ) :
    RelatedLists relation (left.map convert) right ↔
      RelatedLists (fun a c => relation (convert a) c) left right := by
  induction left generalizing right with
  | nil => cases right <;> simp [RelatedLists]
  | cons head tail ih => cases right <;> simp [RelatedLists, ih]

theorem relatedUnique {α β : Type} (relation : α → β → Prop)
    (functional : ∀ a b c, relation a b → relation a c → b = c)
    {left : List α} {first second : List β}
    (one : RelatedLists relation left first) (two : RelatedLists relation left second) :
    first = second := by
  induction left generalizing first second with
  | nil => cases first <;> cases second <;> simp_all [RelatedLists]
  | cons head tail ih =>
    cases first with
    | nil => simp [RelatedLists] at one
    | cons a as =>
      cases second with
      | nil => simp [RelatedLists] at two
      | cons b bs =>
        obtain ⟨left, one⟩ := one
        obtain ⟨right, two⟩ := two
        have heads := functional head a b left right
        have tails := ih one two
        rw [heads, tails]

theorem mapMRelatedSound {α β ε : Type} (read : α → Except ε β) (relation : α → β → Prop)
    (items : List α) (ready : ∀ item ∈ items, ∃ value, read item = .ok value ∧ relation item
      value) :
    ∃ values, items.mapM read = .ok values ∧ RelatedLists relation items values := by
  induction items with
  | nil => exact ⟨[], rfl, trivial⟩
  | cons head tail ih =>
    obtain ⟨value, readHead, relatedHead⟩ := ready head (by simp)
    obtain ⟨values, readTail, relatedTail⟩ := ih (fun item member => ready item (by simp [member]))
    refine ⟨value :: values, ?_, relatedHead, relatedTail⟩
    simp only [List.mapM_cons, readHead, readTail, bind, pure, Except.bind, Except.pure]

theorem recordSnapshotUnique {address : AddressMap} {world : World} {logical : LogicalRef}
    {first second : Fvapi.Json.Value} (left : recordSnapshot address world logical first)
    (right : recordSnapshot address world logical second) : first = second := by
  obtain ⟨payloadA, foundA, sameA⟩ := left
  obtain ⟨payloadB, foundB, sameB⟩ := right
  have same := Option.some.inj (foundA.symm.trans foundB)
  cases same
  exact sameA.trans sameB.symm

theorem snapshotsNativeExact (hash : Hash) (root : Fvapi.Store.SealedRoot)
    (references : List Fvapi.Store.LogicalRef) (items : List Fvapi.Json.Value)
    (ready : ∀ logical ∈ references, Stored hash (FvapiSpec.Store.Formats.Convert.world
      root.data.world)
      (.record (FvapiSpec.Store.Formats.Convert.record (root.data.address logical)))) :
    references.mapM (fun logical => Fvapi.Store.logicalSnapshot root logical
      (FvapiSpec.Store.Formats.Convert.hashBack hash)) = .ok items ↔
    snapshots (toAddress root.data.address) (FvapiSpec.Store.Formats.Convert.world root.data.world)
      (references.map toLogicalRef) items := by
  have reads : ∀ logical ∈ references, ∃ value,
      Fvapi.Store.logicalSnapshot root logical (FvapiSpec.Store.Formats.Convert.hashBack hash) =
        .ok value ∧ recordSnapshot (toAddress root.data.address)
          (FvapiSpec.Store.Formats.Convert.world root.data.world) (toLogicalRef logical) value := by
    intro logical member
    obtain ⟨payload, found, read⟩ := recordSnapshotStored hash root.data (root.data.address logical)
      (ready logical member)
    refine ⟨_, read, payload, ?_, ?_⟩
    · simpa only [toAddress, logicalRefRoundTrip, model_record] using found
    · simp only [toAddress, logicalRefRoundTrip, model_record]
  obtain ⟨actual, computed, related⟩ := mapMRelatedSound _ _ references reads
  have actualRelated : snapshots (toAddress root.data.address)
      (FvapiSpec.Store.Formats.Convert.world root.data.world) (references.map toLogicalRef)
        actual :=
    (relatedMapLeft _ _ _ _).mpr related
  constructor
  · intro same
    have values := Except.ok.inj (computed.symm.trans same)
    exact values ▸ actualRelated
  · intro specified
    have same := relatedUnique (recordSnapshot (toAddress root.data.address)
      (FvapiSpec.Store.Formats.Convert.world root.data.world))
      (fun _ _ _ left right => recordSnapshotUnique left right) actualRelated specified
    exact same ▸ computed

end FvapiProof.Store.Snapshot
