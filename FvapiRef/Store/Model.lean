import Fvapi.Store.Model
import FvapiRef.Store.Hist

namespace Fvapi.Store

open Fvapi.Json

def Attempt.Shape (a : Attempt) : Prop := 0 < a.number ∧ 0 < a.version ∧ 0 < a.event ∧
  a.claimed ≤ a.expires ∧ a.expires ≤ maxNumber ∧
  (a.ended.isSome = true ↔ a.state ≠ .active) ∧
  ∀ t ∈ a.ended, a.claimed ≤ t ∧ t ≤ maxNumber

theorem Attempt.shapeFast_iff (a : Attempt) : a.shapeFast = true ↔ a.Shape := by
  cases h : a.ended <;>
    simp [Attempt.shapeFast, Attempt.Shape, h]

def Attempt.Valid (a : Attempt) : Prop := a.Shape ∧
  a.number ≤ maxNumber ∧ a.version ≤ maxNumber ∧ a.event ≤ maxNumber

def AttemptEvolution (past : Hist Attempt) (next : Attempt) : Prop := next.Shape ∧
  next.event = past.length + 1 ∧
  (match latestAttempt past next.number with
   | none => next.number = attemptCount past + 1 ∧ next.version = 1
   | some previous => next.version = previous.version + 1 ∧
       next.claimed = previous.claimed ∧ next.expires = previous.expires)

def AttemptHistoryFrom (past : Hist Attempt) : List Attempt → Prop
  | [] => True
  | next :: rest => next.Valid ∧ AttemptEvolution past next ∧
      AttemptHistoryFrom (past ++ [next]) rest

def Row.Open (r : Row) : Prop := r.state = .queued ∨ r.state = .beingProved

/-- The attempt events are 1..A in chronological order. -/
def EventsExact (xs : Hist Attempt) : Prop := xs.toList.map Attempt.event = List.range' 1 xs.length

/-- `EventsExact` in one newest-first pass over the spine (events A, A−1, …, 1), no list built. -/
def eventsChain : Nat → List Attempt → Bool
  | n, [] => n == 0
  | n, a :: rest => a.event == n && eventsChain (n - 1) rest

private theorem eventsChain_spine (xs : List Attempt) :
    eventsChain xs.length xs = true ↔ xs.reverse.map Attempt.event = List.range' 1 xs.length := by
  induction xs with
  | nil => simp [eventsChain]
  | cons a rest ih =>
    have last :
        List.range' 1 (rest.length + 1) = List.range' 1 rest.length ++ [rest.length + 1] := by
      rw [List.range'_concat]; simp only [Nat.one_mul, Nat.add_comm]
    simp only [List.length_cons, eventsChain, Nat.add_sub_cancel, Bool.and_eq_true, beq_iff_eq, ih,
      List.reverse_cons, List.map_append, List.map_cons, List.map_nil, last]
    constructor
    · rintro ⟨event, chain⟩
      rw [event, chain]
    · intro same
      have parts := List.append_inj' same (by simp)
      exact ⟨by simpa using parts.2, parts.1⟩

theorem eventsChain_iff (xs : Hist Attempt) :
    eventsChain xs.length xs.newest = true ↔ EventsExact xs := by
  simpa only [EventsExact, Hist.toList, Hist.length, xs.size_eq] using eventsChain_spine xs.newest

instance eventsExactDecidable (xs : Hist Attempt) : Decidable (EventsExact xs) :=
  decidable_of_iff _ (eventsChain_iff xs)

def Row.Shape (r : Row) : Prop :=
  r.caller = r.origin.caller ∧ r.id = r.origin.id ∧ Hex 32 r.id ∧
  0 < r.revision ∧ 0 < r.seq ∧ 0 < r.count ∧
  r.origin.created ≤ r.updated ∧ r.updated ≤ maxNumber ∧
  (r.entry.isSome = true ↔ r.state = .added) ∧
  (r.reason.isSome = true ↔ r.state = .declined) ∧
  (∀ s ∈ r.reason, Between 1 4096 s) ∧
  (r.origin.kind = .request → r.count = 1 ∧ r.resolved = none) ∧
  (∀ a ∈ r.attempts, a.Shape) ∧
  EventsExact r.attempts

def Row.Valid (r : Row) : Prop := r.Shape ∧ r.revision ≤ maxNumber ∧ r.seq ≤ maxNumber ∧
  r.count ≤ maxNumber ∧ AttemptHistoryFrom Hist.empty r.attempts.toList

def idempotentOrigin (s : State) (caller key : String) : Option Origin :=
  s.origins.find? fun o => o.caller == caller && o.kind == .request &&
    (match o.idempotency with | none => false | some saved => saved == key)

def coalescingRow (s : State) (caller : String) (keys : Keys) : Option Row :=
  s.revisions.find? fun r => r.caller == caller && r.origin.kind == .miss &&
    r.origin.keys == keys && (r.state == .queued || r.state == .beingProved) && rowIsCurrent s r

def rowIds (s : State) : List String := s.origins.map Origin.id
def answerIds (s : State) : List String := s.answers.map Answer.id

def catalogAtPrefix (s : State) (operation : Nat) : Nat :=
  (s.authority.keepPrefix operation).newest.foldl (fun n event =>
    n + event.roots.countP (fun ref => match ref with | .entry _ => true | _ => false)) 0

def generationBoundary (s : State) (generation : Nat) : Nat :=
  s.authority.prefixWhileLength (fun event => event.generation ≤ generation)

/-- A committed source is a whole group boundary. A working source names a prefix of the
current in-flight group (base generation+1); it never pretends that prefix was genesis. -/
abbrev BasisDenotes (b : Basis) (s : State) : Prop :=
  b.operation ≤ s.counters.operation ∧ b.generation ≤ maxNumber ∧
  b.catalog = catalogAtPrefix s b.operation ∧
  ((b.generation = 0 ∧ b.operation = 0) ∨
   (0 < b.generation ∧ b.generation ≤ s.generation ∧
    b.operation = generationBoundary s b.generation ∧
    prefixGeneration s b.operation = b.generation) ∨
   (b.generation = s.generation + 1 ∧
    generationBoundary s s.generation < b.operation ∧
    prefixGeneration s b.operation = b.generation))

def Basis.ValidAt (b : Basis) (s : State) : Prop :=
  b.store = s.store ∧ b.decisionOperation = s.counters.operation ∧ BasisDenotes b s

instance attemptShapeDecidable (a : Attempt) : Decidable a.Shape :=
  decidable_of_iff _ (Attempt.shapeFast_iff a)
instance rowShapeDecidable (r : Row) : Decidable r.Shape := by
  unfold Row.Shape Between
  infer_instance
instance basisDenotesDecidable (b : Basis) (s : State) : Decidable (BasisDenotes b s) := by
  unfold BasisDenotes
  infer_instance
instance basisValidAtDecidable (b : Basis) (s : State) : Decidable (b.ValidAt s) := by
  unfold Basis.ValidAt
  infer_instance
instance attemptEvolutionDecidable (past : Hist Attempt) (next : Attempt) :
    Decidable (AttemptEvolution past next) := by
  unfold AttemptEvolution
  split <;> infer_instance

end Fvapi.Store
