import FvapiProof.Store.Members

open private Fvapi.Store.matchedMembers Fvapi.Store.matchFits Fvapi.Store.selectedKeys
  from Fvapi.Store.Members
open private Fvapi.Store.matchCollection Fvapi.Store.knownMembers from FvapiRef.Store.ReadValues

/-! C7, the match collections: the check of a stored match list = the reference's, refusals
included; its members built into values = the reviewed read over any selector that names the same
members. -/
namespace FvapiProof.Store.Matches

open Fvapi.Store Fvapi.Json
open FvapiProof.Store.ReadPages (listOf)
open FvapiProof.Store.Members (ok_bind)

/-- The shipped keyed lookup = the state's scan. -/
theorem entry_lookup (state : State) : (fun identity =>
    ((groupsOf (fun entry : Entry => genKey (.entry entry.identity)) state.entries).at
      (genKey (.entry identity))).head?) = entryAt state :=
  funext fun identity => OpeningKeys.entry_at state identity

theorem loop_all {α ε : Type} {body : α → PUnit → Except ε (ForInStep PUnit)} {fits : α → Bool}
    {cause : ε} (step : ∀ x u, body x u =
      if fits x then .ok (.yield PUnit.unit) else .error cause) :
    ∀ (xs : List α), (forIn xs PUnit.unit body : Except ε PUnit) =
      if xs.all fits then .ok PUnit.unit else .error cause
  | [] => rfl
  | x :: xs => by
    rw [List.forIn_cons, step]
    by_cases here : fits x = true
    · simp only [here, ↓reduceIte, loop_all step xs, List.all_cons, Bool.true_and]
      rfl
    · simp only [Bool.not_eq_true] at here
      simp only [here, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.false_and]
      rfl

theorem matched_eq (root : SealedRoot) (data : CandidateData) (caller collection : String)
    (filter : Value) (owner : Option BlobRef) (hash : Hash) :
    Fvapi.Store.matchCollection root data caller collection filter owner hash =
      (Fvapi.Store.matchedMembers (entryAt root.state) data caller collection filter owner
        hash).map (·.map entryValue) := by
  unfold Fvapi.Store.matchCollection Fvapi.Store.matchedMembers
  dsimp only
  split
  · rfl
  cases storedMatches data caller collection filter owner hash with
  | error error => rfl
  | ok members =>
    simp only [ok_bind]
    rw [loop_all (cause := RuntimeError.semantic .invalid)
      (fits := Fvapi.Store.matchFits (entryAt root.state) collection filter
        (Fvapi.Store.selectedKeys collection filter))]
    · split <;> rfl
    · intro identity _
      unfold Fvapi.Store.matchFits Fvapi.Store.selectedKeys
      cases entryAt root.state identity with
      | none => rfl
      | some entry =>
        by_cases other : collection = "other_matches"
        · subst other
          by_cases hit : identity = entryId (field filter "hit")
          · simp [hit]
            rfl
          · simp only [hit, ↓reduceIte, and_false, false_or, decide_false, Bool.not_false,
              Bool.true_and, decide_eq_true_eq]
            split <;> rename_i fits
            · rfl
            · rw [ite_eq_left (Decidable.not_not.mp fits)]
              rfl
        · simp only [other, false_and, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and,
            decide_eq_true_eq]
          split <;> rename_i fits
          · rfl
          · rw [ite_eq_left (Decidable.not_not.mp fits)]
            rfl

theorem matched_items (root : SealedRoot) (hash : Hash) (members : List EntryId) :
    (listOf (.matched members.toArray)).mapM (PageItem.value root hash) =
      .ok (members.map entryValue) := by
  show (members.map PageItem.entry).mapM (PageItem.value root hash) = _
  induction members with
  | nil => rfl
  | cons identity rest ih =>
    rw [List.map_cons, List.mapM_cons, ih]
    rfl

theorem stored_nodup {data : CandidateData} {caller collection : String} {filter : Value}
    {owner : Option BlobRef} {hash : Hash} {members : List EntryId}
    (stored : storedMatches data caller collection filter owner hash = .ok members) :
    members.Nodup := by
  unfold storedMatches at stored
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    at stored
  repeat' split at stored
  all_goals first
    | (cases stored; done)
    | (cases stored
       exact Decidable.not_not.mp ‹_›)

/-- What the check accepts: a list without repetition of entries that the state holds. -/
theorem matched_facts {state : State} {data : CandidateData} {caller collection : String}
    {filter : Value} {owner : Option BlobRef} {hash : Hash} {members : List EntryId}
    (found : Fvapi.Store.matchedMembers (entryAt state) data caller collection filter owner hash =
      .ok members) :
    ¬ (collection = "other_matches" ∧ (entryAt state (entryId (field filter "hit"))).isNone) ∧
      members.Nodup ∧ ∀ identity ∈ members, (entryAt state identity).isSome := by
  unfold Fvapi.Store.matchedMembers at found
  split at found
  · cases found
  · rename_i here
    cases stored : storedMatches data caller collection filter owner hash with
    | error error => rw [stored] at found; cases found
    | ok kept =>
      rw [stored, ok_bind] at found
      split at found
      · cases found
      · rename_i fits
        cases found
        rw [Decidable.not_not, List.all_eq_true] at fits
        refine ⟨here, stored_nodup stored, fun identity inside => ?_⟩
        have one := fits identity inside
        unfold Fvapi.Store.matchFits at one
        cases held : entryAt state identity with
        | none => simp [held] at one
        | some _ => rfl

/-- The accepted members are what the reviewed read returns over a selector that names them. -/
theorem matched_read {root : SealedRoot} {data : CandidateData} {caller collection : String}
    {filter : Value} {owner : Option BlobRef} {hash : Hash} {members : List EntryId}
    {select : CollectionSelector}
    (guard : ¬ (¬ ScalarDenotes .token (.str caller) ∨
      ¬ collectionFilterValid collection filter ∨ ¬ JsonValid filter))
    (matched : collection ∈ ["other_matches", "key_matches"])
    (named : (if collection = "other_matches" then
        select.otherMatches root.state caller ⟨(member (field filter "keys") "spec_id").bind
          Value.asStr?, (member (field filter "keys") "artifact_sha256").bind Value.asStr?,
          (member (field filter "keys") "statement_digest").bind Value.asStr?⟩
            (entryId (field filter "hit"))
      else select.keyMatches root.state caller ⟨(member (field filter "keys") "spec_id").bind
          Value.asStr?, (member (field filter "keys") "artifact_sha256").bind Value.asStr?,
          (member (field filter "keys") "statement_digest").bind Value.asStr?⟩
            (textAt filter "key_name")) = members)
    (found : Fvapi.Store.matchedMembers (entryAt root.state) data caller collection filter owner
      hash = .ok members) :
    readCollectionWithSelector root caller collection filter select hash =
      .ok (members.map entryValue) := by
  obtain ⟨here, distinct, held⟩ := matched_facts found
  have known : Fvapi.Store.knownMembers root.state members = true := by
    simp only [Fvapi.Store.knownMembers, distinct, decide_true, Bool.true_and, List.all_eq_true]
    exact held
  simp only [List.mem_cons, List.not_mem_nil, or_false] at matched
  rcases matched with rfl | rfl
  · have missing : collectionMissingTarget root.state caller "other_matches" filter = none := by
      simp only [true_and] at here
      simp [collectionMissingTarget, here]
    have kind : internalKind "other_matches" = none := rfl
    simp only [↓reduceIte] at named
    unfold readCollectionWithSelector
    simp only [guard, missing, kind, named, known, ↓reduceIte, not_true_eq_false]
    rfl
  · have missing : collectionMissingTarget root.state caller "key_matches" filter = none := by
      simp [collectionMissingTarget]
    have kind : internalKind "key_matches" = none := rfl
    have other : ¬ ("key_matches" = "other_matches") := by decide
    simp only [other, ↓reduceIte] at named
    unfold readCollectionWithSelector
    simp only [guard, missing, kind, other, named, known, ↓reduceIte, not_true_eq_false]
    rfl

end FvapiProof.Store.Matches
