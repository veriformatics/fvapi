import FvapiProof.Lookup.Plan
import FvapiProof.Lookup.Unique

/-! What the writer decides is still the first in the order at its own place (contract
`docs/contracts/U5-lookup.md` L6): an accepted basis = nothing was admitted since the root. -/
namespace FvapiProof.Lookup

open Fvapi.Json FvapiSpec.Store FvapiSpec.StoreServe FvapiSpec.Lookup
open FvapiSpec.StoreModel (toKeys toEntryId toState)

/-! ## A library that grows -/

/-- What is there stays; what comes is counted. -/
def Grows (start state : State) : Prop := ∃ more, state.entries = start.entries ++ more ∧
  state.counters.catalog = start.counters.catalog + more.length

theorem Grows.refl (state : State) : Grows state state := ⟨[], by simp, rfl⟩

theorem Grows.trans {one two three : State} : Grows one two → Grows two three →
    Grows one three := by
  rintro ⟨more, entries, count⟩ ⟨more', entries', count'⟩
  exact ⟨more ++ more', by rw [entries', entries, List.append_assoc],
    by rw [count', count, List.length_append, Nat.add_assoc]⟩

theorem Grows.same {start state : State} (grows : Grows start state)
    (count : state.counters.catalog = start.counters.catalog) : state.entries = start.entries := by
  obtain ⟨more, entries, is⟩ := grows
  have none : more = [] := List.length_eq_zero_iff.mp (by omega)
  rw [entries, none, List.append_nil]

theorem success_grows {s next : State} {facts : Facts} {ids : Selection} {c : Command}
    {result : Result} (success : Success s facts ids c next result) : Grows s next := by
  cases success
  all_goals first
    | exact Grows.refl s
    | exact ⟨_, rfl, rfl⟩

theorem apply_grows {policy : OwnerPolicy} {s next : State} {c : Command} {f : Facts}
    {result : Except Error Result} (applied : Apply policy s c f next result) : Grows s next := by
  cases applied with
  | rejected => exact Grows.refl s
  | accepted _ _ success => exact success_grows success

variable {hash : Hash} {now : Nat} {address : AddressMap} {more : List Entropy}

theorem turn_grows {before : State} {objects next : ObjectObservations} {value : Value}
    {tape rest : List Entropy} {effect : Effect}
    (turn : Turn hash now address before objects value tape rest next (.ok effect)) :
    Grows before effect.state := by
  cases turn with
  | done _ _ decision _ => cases decision with | effect applied => exact apply_grows applied

theorem serves_grows {before final : State} {objects : ObjectObservations} {commands : List Value}
    {tape : List Entropy} {outcomes : List (Except DecisionError Outcome)}
    (serves : Serves hash now address more before objects commands tape final outcomes) :
    Grows before final := by
  induction serves with
  | nil => exact Grows.refl _
  | refused _ _ ih => exact ih
  | done turn _ ih => exact (turn_grows turn).trans ih

theorem settles_grows {before after : State} {objects : ObjectObservations}
    {commands : List Value} {tape : List Entropy} {outcomes : List (Except DecisionError Outcome)}
    (settles : Settles hash now address more before objects commands tape after outcomes) :
    Grows before after := by
  cases settles with
  | same => exact Grows.refl _
  | commits serves _ =>
    obtain ⟨more, entries, count⟩ := serves_grows serves
    exact ⟨more, entries, count⟩

theorem since_grows {start state : State} (since : Since hash start state) :
    Grows start state := by
  induction since with
  | here => exact Grows.refl _
  | run _ settles ih => exact ih.trans (settles_grows settles)

/-! ## A command at its place in a run -/

theorem serves_at {final : State} {command : Value} {later : List Value} {outcome : Outcome} :
    ∀ {earlier : List Value} {before : State}
    {objects : ObjectObservations} {tape : List Entropy}
    {outcomes : List (Except DecisionError Outcome)},
    Serves hash now address more before objects (earlier ++ command :: later) tape final outcomes →
    outcomes[earlier.length]? = some (.ok outcome) →
    ∃ state left there next rest effect,
      Serves hash now address left before objects earlier tape state
        (outcomes.take earlier.length) ∧
      Turn hash now address state there command left rest next (.ok effect) ∧
      outcome = ⟨effect.result, effect.state.counters⟩
  | [], before, objects, tape, outcomes, serves, at_ => by
    cases serves with
    | refused _ _ => simp at at_
    | done turn _ =>
      simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq, Except.ok.injEq]
        at at_
      exact ⟨_, _, _, _, _, _, .nil, turn, at_.symm⟩
  | first :: rest, before, objects, tape, outcomes, serves, at_ => by
    cases serves with
    | refused turn serves =>
      simp only [List.length_cons, List.getElem?_cons_succ] at at_
      obtain ⟨state, left, there, next, over, effect, before', here, is⟩ := serves_at serves at_
      exact ⟨state, left, there, next, over, effect, .refused turn before', here, is⟩
    | done turn serves =>
      simp only [List.length_cons, List.getElem?_cons_succ] at at_
      obtain ⟨state, left, there, next, over, effect, before', here, is⟩ := serves_at serves at_
      exact ⟨state, left, there, next, over, effect, .done turn before', here, is⟩

/-! ## The lookup decided -/

theorem ranked_entries {one two : State} (same : two.entries = one.entries) {keys : Keys}
    {found : List EntryId} (ranked : Ranked one keys found) : Ranked two keys found := by
  have candidates : Candidate two keys = Candidate one keys := by
    funext entry
    simp only [Candidate, same]
  unfold Ranked at ranked ⊢
  rw [candidates]
  exact ranked

/-- An accepted lookup answers what it selects, over a library that is still the one it was made
over; a row goes with a miss. -/
theorem lookup_decided {s next : State} {lookup : Lookup} {facts : Facts} {result : Result}
    (applied : Apply structuralPolicy s (.lookup lookup) facts next (.ok result)) :
    lookup.expectedCatalog = s.counters.catalog ∧ ∃ answer row, result = .answer answer row ∧
      answer.result = .lookup lookup.keys lookup.selected ∧
      (row.isSome ↔ lookup.selected = none) := by
  cases applied with
  | accepted fails _ success =>
    have basis := Classical.not_not.mp fun bad => fails _ (.basis bad)
    refine ⟨basis.2.1, ?_⟩
    cases success
    all_goals subst_vars
    all_goals refine ⟨_, _, rfl, ?_, ?_⟩
    all_goals simp_all

end FvapiProof.Lookup
