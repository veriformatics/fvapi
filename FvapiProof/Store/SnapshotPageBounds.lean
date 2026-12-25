import FvapiProof.Store.SnapshotPage
import FvapiProof.Store.Model.PreservesRows

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store

theorem relatedLength {α β : Type} {relation : α → β → Prop} {left : List α} {right : List β}
    (related : RelatedLists relation left right) : left.length = right.length := by
  induction left generalizing right with
  | nil => cases right <;> simp_all [RelatedLists]
  | cons head tail ih =>
    cases right with
    | nil => simp [RelatedLists] at related
    | cons other rest =>
      obtain ⟨_, related⟩ := related
      exact congrArg Nat.succ (ih related)

theorem validCollectionLengths {state : State} (valid : state.Valid) :
    state.entries.length ≤ maxNumber ∧ state.revisions.length ≤ maxNumber ∧
      state.answers.length ≤ maxNumber := by
  have bounds := valid.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, answers, changes, entries⟩ := valid.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← entries]
    exact bounds ("catalog", state.counters.catalog) (by simp [counterPairs])
  · rw [← changes]
    exact bounds ("change", state.counters.change) (by simp [counterPairs])
  · rw [← answers]
    exact bounds ("answer", state.counters.answer) (by simp [counterPairs])

theorem knownMembersLength {state : State} {members : List EntryId}
    (valid : state.Valid) (known : KnownMembers state members) : members.length ≤ maxNumber := by
  have subset : members ⊆ state.entries.map Entry.identity := by
    intro identity member
    obtain ⟨entry, selected⟩ := known.2 identity member
    have included := List.mem_of_find?_eq_some selected
    have same := List.find?_some selected
    exact List.mem_map.mpr ⟨entry, included, by simpa using same⟩
  have length := known.1.length_le_of_subset subset
  have bound := (validCollectionLengths valid).1
  simp only [List.length_map] at length
  omega

theorem attemptHistoryMembers {past attempts : List Attempt}
    (history : AttemptHistoryFrom past attempts) : ∀ attempt ∈ attempts, attempt.Valid := by
  induction attempts generalizing past with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨valid, _, rest⟩ := history
    intro attempt member
    rcases List.mem_cons.mp member with rfl | member
    · exact valid
    · exact ih rest attempt member

theorem rowAttemptsLength {row : Row} (valid : row.Valid) : row.attempts.length ≤ maxNumber := by
  have history := valid.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, events⟩ := valid.1
  by_cases empty : row.attempts.length = 0
  · omega
  · have present : row.attempts.length ∈ List.range' 1 row.attempts.length :=
      List.mem_range'.mpr ⟨row.attempts.length - 1, by omega, by omega⟩
    rw [← events] at present
    obtain ⟨attempt, member, event⟩ := List.mem_map.mp present
    have bound := (attemptHistoryMembers history attempt member).2.2.2
    omega

theorem pinnableCollectionLength {policy : CollectionPolicy} {state : State}
    {address : AddressMap} {world : World} {query : Query} {items : List Fvapi.Json.Value}
    (valid : state.Valid) (denotes : CollectionDenotes policy state address world query items)
    (pinnable : (collectionPurpose query.collection).isSome = true) : items.length ≤ maxNumber := by
  cases selected : query.collection
  all_goals first
    | solve | simp [collectionPurpose, selected] at pinnable
    | skip
  all_goals simp only [CollectionDenotes, selected] at denotes
  case rows =>
    obtain ⟨_, rows, _, unique, members, snapshots⟩ := denotes
    have subset : rows ⊆ state.revisions := by
      intro row member
      exact (List.mem_filter.mp ((members row).mp member).1).1
    have length := unique.length_le_of_subset subset
    have size := relatedLength snapshots
    simp only [List.length_map] at size
    have bound := (validCollectionLengths valid).2.1
    omega
  case answers =>
    obtain ⟨_, snapshots⟩ := denotes
    have size := relatedLength snapshots
    have length := List.length_filter_le
      (fun answer : Answer => answer.caller == query.caller) state.answers
    simp only [List.length_map] at size
    have bound := (validCollectionLengths valid).2.2
    omega
  case attempts =>
    obtain ⟨_, row, attempts, refs, member, _, _, _, projection, payload, _, _, related⟩ := denotes
    have unique : attempts.Nodup := projection.1.imp (by
      intro a b less equal
      cases equal
      omega)
    have subset : attempts ⊆ row.attempts := by
      intro attempt member
      have selected := (projection.2 attempt).mp member
      exact List.mem_reverse.mp (List.mem_of_find?_eq_some selected)
    have length := unique.length_le_of_subset subset
    have size := relatedLength related
    have bound := rowAttemptsLength (FvapiProof.Store.Model.rowValid valid member)
    omega
  case catalog =>
    obtain ⟨_, members, _, unique, known, snapshots⟩ := denotes
    have length := knownMembersLength valid ⟨unique, known⟩
    have size := relatedLength snapshots
    simp only [List.length_map] at size
    omega
  case otherMatches =>
    obtain ⟨_, members, _, unique, known, rfl⟩ := denotes
    simpa only [List.length_map] using knownMembersLength valid ⟨unique, known⟩
  case keyMatches =>
    obtain ⟨_, members, _, unique, known, rfl⟩ := denotes
    simpa only [List.length_map] using knownMembersLength valid ⟨unique, known⟩

theorem pinnedCollectionBounds {hash : Hash} {limits : Limits} {policy : CollectionPolicy}
    {pin : PinnedCollection} (valid : pin.Valid hash limits policy) :
    pin.context.Valid ∧ pin.items.length ≤ maxNumber := by
  obtain ⟨snapshot, _, representation, binding, denotes⟩ := valid
  obtain ⟨contextValid, _, _, _, _, _, _, purpose⟩ := binding
  exact ⟨contextValid, pinnableCollectionLength representation.2.1.1 denotes
    (by simp only [purpose, Option.isSome_some])⟩

end FvapiProof.Store.Snapshot
