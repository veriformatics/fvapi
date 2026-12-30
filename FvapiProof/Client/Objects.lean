import Fvapi.Client.Objects
import FvapiProof.Bundle.Take
import FvapiProof.Client.Asking

/-! Archives + pieces: what is asked for, what comes back (contract U9 C1, D5). -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes Export pieceCounts)
open Fvapi.Client FvapiSpec.Client

variable {hash : Bytes → String} {args : List String} {base : Log}

/-- The service of these settings, if they have one, is the one that the log's files name. -/
def Serves (base : Log) (settings : Settings) : Prop :=
  ∀ service, settings.service = .ok service → Set base service

theorem needs_does {P : Ask → Prop} (settings : Settings) :
    Does P settings.needs fun _ service => settings.service = .ok service := by
  rw [Settings.needs]
  split
  · rename_i service same
    exact Does.pure (value := service) fun _ => same
  · exact .stop trivial

theorem told_plain (service : Service) (heard : Heard) : Plain (heard.told service) := by
  cases heard with
  | answer status response =>
    cases response with
    | json value =>
      rw [Heard.told]
      split <;> exact trivial
    | bytes => exact trivial
  | proxy | bad | unsupported | lost => exact trivial

theorem given_whole {service : Service} {promised : Bool} {fits : Bytes → Bool} {heard : Heard}
    {bytes : Bytes} (same : Given.of service promised fits heard = .whole bytes) :
    heard = .answer 200 (.bytes bytes) ∧ fits bytes = true := by
  rw [Given.of.eq_def] at same
  split at same
  · split at same
    · rename_i fine
      cases same
      exact ⟨rfl, fine⟩
    · cases same
  · split at same <;> cases same
  · cases same

theorem given_ended {service : Service} {promised : Bool} {fits : Bytes → Bool} {heard : Heard}
    {told : Told} (same : Given.of service promised fits heard = .ended told) : Plain told := by
  rw [Given.of.eq_def] at same
  split at same
  · split at same <;> cases same
  · split at same
    · cases same
    · cases same
      exact told_plain service _
  · cases same
    exact told_plain service _

theorem cleared_does {P : Ask → Prop} {sha256 : String} (fine : P (.forget sha256))
    (kept : Option Bytes) : Does P (cleared sha256 kept) fun _ _ => True := by
  rw [cleared]
  split
  · exact .put fine fun _ _ _ => trivial
  · exact .pure fun _ => trivial

/-- An archive from the cache or from the service, never another one than its name says. -/
theorem archive_does {settings : Settings} (online : Online args) (serves : Serves base settings)
    {promised : Bool} {sha256 : String} {fits : Bytes → Bool} (name : Sha256 sha256)
    (proper : Proper hash args base (Request.archive sha256))
    (right : ∀ bytes, fits bytes = true → hash bytes = sha256) :
    Does (Allowed hash args base) (archive settings promised sha256 fits) fun log got =>
      ∀ bytes, got = .ok bytes → fits bytes = true ∧ (⟨.kept sha256, some bytes⟩ ∈ log ∨
        (∃ service, settings.service = .ok service ∧
          Answers log service (Request.archive sha256) 200 (.bytes bytes)) ∧
            ⟨.keep sha256 bytes, ()⟩ ∈ log) := by
  refine .of_goes fun start => ?_
  rw [archive]
  refine goes_put name .refl fun kept grown => ?_
  split
  · rename_i bytes same
    refine goes_pure grown fun other is => ?_
    cases is
    obtain ⟨there, fine⟩ := Option.filter_eq_some_iff.mp same
    exact ⟨fine, .inl (there ▸ last_mem)⟩
  · refine goes_bind (cleared_does (P := Allowed hash args base) name kept) grown
      fun _ _ _ grown _ => ?_
    refine goes_bind (needs_does settings) grown fun log service _ grown is => ?_
    refine goes_bind (ask_does online (serves service is) proper) grown
      fun log heard _ grown comes => ?_
    split
    · rename_i bytes given
      obtain ⟨heard_, fine⟩ := given_whole given
      refine goes_put ⟨name, right bytes fine⟩ grown fun _ grown =>
        goes_pure grown fun other is' => ?_
      cases is'
      exact ⟨fine, .inr ⟨⟨service, is, Answers.mono (comes 200 _ heard_)
        (List.subset_append_left _ _)⟩, last_mem⟩⟩
    · exact goes_pure grown fun _ is => by cases is
    · rename_i told given
      exact goes_stop grown (given_ended given)

/-! ## Pieces -/

theorem absent_does (each : Export) : ∀ (places : List Nat),
    (∀ place ∈ places, Sha256 (each.pieces.getD place "")) →
      Does (Allowed hash args base) (absent hash each places)
        fun _ missing => ∀ place ∈ missing, place ∈ places
  | [], _ => .pure fun _ _ inside => by cases inside
  | place :: places, names => by
    refine .of_goes fun start => ?_
    rw [absent]
    refine goes_put (names place (by simp)) .refl fun kept grown => ?_
    have others : Does (Allowed hash args base) (absent hash each places)
        fun _ missing => ∀ place ∈ missing, place ∈ places :=
      absent_does each places fun other inside => names other (by simp [inside])
    split
    · exact goes_last others grown fun _ _ _ inside other there =>
        List.mem_cons_of_mem _ (inside other there)
    · refine goes_bind (cleared_does (P := Allowed hash args base) (names place (by simp)) kept)
        grown fun _ _ _ grown _ => goes_bind others grown fun log missing _ grown inside =>
          goes_pure grown fun other there => ?_
      rcases List.mem_cons.mp there with rfl | there
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (inside other there)

theorem fours_mem {α : Type} : ∀ {list : List α}, ∀ batch ∈ fours list, ∀ one ∈ batch, one ∈ list
  | a :: b :: c :: d :: rest, batch, inside, one, member => by
    rw [fours] at inside
    rcases List.mem_cons.mp inside with rfl | inside
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      rcases member with h | h | h | h <;> simp [h]
    · simp [fours_mem batch inside one member]
  | [], batch, inside, _, _ => by cases inside
  | [a], batch, inside, _, member | [a, b], batch, inside, _, member
  | [a, b, c], batch, inside, _, member => by
    cases List.mem_singleton.mp inside
    exact member

/-- A thing that came for a name: whole ones are the name's, an end tells of nothing. -/
def Came (hash : Bytes → String) (pair : String × Given) : Prop :=
  (∀ bytes, pair.2 = .whole bytes → Sha256 pair.1 ∧ hash bytes = pair.1) ∧
    ∀ told, pair.2 = .ended told → Plain told

theorem keepAll_does : ∀ {given : List (String × Given)}, (∀ pair ∈ given, Came hash pair) →
    Does (Allowed hash args base) (keepAll given)
      fun _ other => ∀ told, other = some (.ended told) → Plain told
  | [], _ => .pure fun _ _ same => by cases same
  | (sha256, .whole bytes) :: rest, came => by
    refine .of_goes fun start => ?_
    rw [keepAll]
    exact goes_put ((came _ List.mem_cons_self).1 bytes rfl) .refl fun _ grown =>
      goes_last (keepAll_does fun pair inside => came pair (List.mem_cons_of_mem _ inside)) grown
        fun _ _ _ holds => holds
  | (sha256, .lacking why) :: rest, came => by
    refine .of_goes fun start => ?_
    rw [keepAll]
    · exact goes_bind (keepAll_does fun pair inside => came pair (List.mem_cons_of_mem _ inside))
        .refl fun _ _ _ grown _ => goes_pure grown fun _ same => by cases same
    · intro bytes same
      cases same
  | (sha256, .ended told) :: rest, came => by
    refine .of_goes fun start => ?_
    rw [keepAll]
    · refine goes_bind (keepAll_does fun pair inside => came pair (List.mem_cons_of_mem _ inside))
        .refl fun _ _ _ grown _ => goes_pure grown fun _ same => ?_
      cases same
      exact (came _ List.mem_cons_self).2 told rfl
    · intro bytes same
      cases same

theorem piece_name {each : Export} {place : Nat} {object : Bytes}
    (counts : pieceCounts hash each place object = true) :
    hash object = each.pieces.getD place "" := by
  obtain ⟨sha256, there, fine⟩ := (FvapiProof.Bundle.piece_iff ..).mp counts
  rw [List.getD_eq_getElem?_getD, there]
  exact fine.digest

theorem fetchPieces_does {service : Service} (online : Online args) (set : Set base service)
    {sha256 : String} (each : Export) : ∀ (batches : List (List Nat)),
    (∀ batch ∈ batches, ∀ place ∈ batch, Sha256 (each.pieces.getD place "") ∧
      Proper hash args base (Request.piece sha256 (each.pieces.getD place ""))) →
      Does (Allowed hash args base) (fetchPieces hash service sha256 each batches) fun _ _ => True
  | [], _ => .pure fun _ => trivial
  | batch :: batches, names => by
    refine .of_goes fun start => ?_
    rw [fetchPieces]
    dsimp only
    refine goes_bind (exchange_does online set [1, 2] _ fun request inside => ?_) .refl
      fun log heard _ grown _ => ?_
    · obtain ⟨place, there, rfl⟩ := List.mem_map.mp inside
      exact (names batch List.mem_cons_self place there).2
    · refine goes_bind (keepAll_does fun pair inside => ?_) grown fun log other _ grown plain => ?_
      · obtain ⟨⟨place, heard⟩, there, rfl⟩ := List.mem_map.mp inside
        have there := (List.of_mem_zip there).1
        exact ⟨fun bytes given => ⟨(names batch List.mem_cons_self place there).1,
          piece_name (given_whole given).2⟩, fun told given => given_ended given⟩
      · split
        · exact goes_last (fetchPieces_does online set each batches
            fun other inside => names other (List.mem_cons_of_mem _ inside)) grown
              fun _ _ _ _ => trivial
        · rename_i told
          exact goes_stop grown (plain told rfl)
        · exact goes_pure grown trivial
        · exact goes_pure grown trivial

theorem pieces_named {each : Export} {P : String → Prop} (names : ∀ piece ∈ each.pieces, P piece) :
    ∀ place ∈ List.range each.pieces.length, P (each.pieces.getD place "") := by
  intro place inside
  have short := List.mem_range.mp inside
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem short]
  exact names _ (List.getElem_mem short)

theorem exported_does {settings : Settings} (online : Online args) (serves : Serves base settings)
    {sha256 : String} {each : Export} (names : ∀ piece ∈ each.pieces, Sha256 piece)
    (proper : ∀ piece ∈ each.pieces, Proper hash args base (Request.piece sha256 piece)) :
    Does (Allowed hash args base) (exported hash settings sha256 each) fun log got =>
      ∀ sum, got = .ok sum → ∃ before, log = before ++ [⟨.join each.pieces, sum⟩] := by
  refine .of_goes fun start => ?_
  rw [exported]
  refine goes_bind (absent_does each _ (pieces_named names)) .refl
    fun log missing _ grown inside => ?_
  have joined : ∀ (log : Log) (failed : Option String), Grown (Allowed hash args base) start log →
      Goes (Allowed hash args base) start (match failed with
        | some why => pure (.error why)
        | none => Flow.put (.join each.pieces) >>= fun sum => pure (.ok sum)) log
          fun log (got : Except String Sum) => ∀ sum, got = .ok sum →
            ∃ before, log = before ++ [⟨.join each.pieces, sum⟩] := by
    intro log failed grown
    cases failed with
    | some why => exact goes_pure grown fun _ bad => by cases bad
    | none =>
      exact goes_put names grown fun _ grown => goes_pure grown fun _ same => by
        cases same
        exact ⟨log, rfl⟩
  dsimp only
  split
  · exact goes_bind (M := fun _ _ => True) (.pure fun _ => trivial) grown
      fun log failed _ grown _ => joined log failed grown
  · refine goes_bind (needs_does settings) grown fun log service _ grown is => ?_
    exact goes_bind (fetchPieces_does online (serves service is) each _
      fun batch member place there => pieces_named
        (P := fun piece => Sha256 piece ∧ Proper hash args base (Request.piece sha256 piece))
        (fun piece h => ⟨names piece h, proper piece h⟩) place
        (inside place (fours_mem batch member place there))) grown
        fun log failed _ grown _ => joined log failed grown

end FvapiProof.Client
