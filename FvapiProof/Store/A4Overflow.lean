import FvapiProof.Store.K7Step
import FvapiProof.Store.Model.PreservesRows
import Fvapi.Store.OverflowNew

open private Fvapi.Store.propose Fvapi.Store.overflowing from FvapiRef.Store.Apply

/-! Store walks SW-A4 (`docs/contracts/U4A-storewalk.md` `| SW-A4 |`): the shipped overflow check
`overflowingNew pre` (`Fvapi/Store/OverflowNew.lean`) = the frozen `overflowing` on every `.ok`
proposal of `pre` under `(toState pre).Valid` (`overflowingNew_eq`; `next.Valid` never assumed).
The OLD revisions' fields stay within MAX (`old_bounds`: `Row.Valid`, each `Attempt.Valid`, the
events 1..A bound the attempt count); a proposal pushes at most one NEW revision: a fresh one with
no attempt, or an OLD revision's attempts + the command's appended attempt (`propose_rows`). -/
namespace FvapiProof.Store.A4Overflow

open Fvapi.Store

theorem anyFirst_eq {α : Type} (p : α → Bool) :
    ∀ (k : Nat) (xs : List α), anyFirst p k xs = (xs.take k).any p
  | 0, _ => by simp [anyFirst]
  | _ + 1, [] => by simp [anyFirst]
  | k + 1, x :: xs => by simp [anyFirst, anyFirst_eq p k xs]

theorem anyFirst_one {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    anyFirst p 1 (x :: xs) = p x := by
  show (p x || anyFirst p 0 xs) = p x
  simp [anyFirst]

theorem newest_eq {α : Type} (h : Hist α) : h.newest = h.toList.reverse := by
  simp [FvapiProof.Store.Hist.toList_def]

theorem newest_option {α : Type} (h : Hist α) (o : Option α) :
    (h ++ o.toList).newest = o.toList ++ h.newest := by
  cases o <;> rfl

/-! ### OLD revisions under the spec validity -/

/-- An OLD revision's overflow fields. -/
structure Bounded (x : Row) : Prop where
  revision : x.revision ≤ maxNumber
  count : x.count ≤ maxNumber
  length : x.attempts.length ≤ maxNumber
  attempts : ∀ a ∈ x.attempts.newest, a.number ≤ maxNumber ∧ a.version ≤ maxNumber

theorem historyFrom_valid : ∀ {past l : List FvapiSpec.Store.Attempt},
    FvapiSpec.Store.AttemptHistoryFrom past l → ∀ a ∈ l, a.Valid := by
  intro past l
  induction l generalizing past with
  | nil => intro _ a member; cases member
  | cons next rest ih =>
    intro history a member
    obtain ⟨valid, -, tail⟩ := history
    rcases List.mem_cons.mp member with same | inRest
    · exact same ▸ valid
    · exact ih tail a inRest

theorem length_le_of_events {l : List FvapiSpec.Store.Attempt}
    (events : l.map FvapiSpec.Store.Attempt.event = List.range' 1 l.length)
    (bound : ∀ a ∈ l, a.event ≤ FvapiSpec.Store.maxNumber) :
    l.length ≤ FvapiSpec.Store.maxNumber := by
  cases h : l.length with
  | zero => exact Nat.zero_le _
  | succ n =>
    have mem : n + 1 ∈ l.map FvapiSpec.Store.Attempt.event := by
      rw [events, h, List.mem_range'_1]
      omega
    obtain ⟨a, inL, ev⟩ := List.mem_map.mp mem
    rw [← ev]
    exact bound a inL

theorem old_bounds {s : State} (valid : (FvapiSpec.StoreModel.toState s).Valid) {x : Row}
    (member : x ∈ s.revisions.newest) : Bounded x := by
  have inSpec : FvapiSpec.StoreModel.toRow x ∈ (FvapiSpec.StoreModel.toState s).revisions := by
    simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron]
    exact List.mem_map_of_mem (List.mem_reverse.mpr member)
  obtain ⟨shape, revision, -, count, history⟩ := FvapiProof.Store.Model.rowValid valid inSpec
  have each := historyFrom_valid history
  have inAttempts : ∀ a ∈ x.attempts.newest,
      FvapiSpec.StoreModel.toAttempt a ∈ (FvapiSpec.StoreModel.toRow x).attempts := fun a m => by
    simp only [FvapiSpec.StoreModel.toRow, FvapiSpec.StoreModel.chron]
    exact List.mem_map_of_mem (List.mem_reverse.mpr m)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, events⟩ := shape
  have len := length_le_of_events events fun a m => (each a m).2.2.2
  have lenEq : (FvapiSpec.StoreModel.toRow x).attempts.length = x.attempts.length := by
    simp [FvapiSpec.StoreModel.toRow, FvapiSpec.StoreModel.chron, Hist.length,
      x.attempts.size_eq]
  refine ⟨revision, count, lenEq ▸ len, fun a m => ?_⟩
  have v := each _ (inAttempts a m)
  exact ⟨v.2.1, v.2.2.1⟩

/-! ### The NEW revisions of a `.ok` proposal -/

theorem mem_of_latestRow {s : State} {caller id : String} {old : Row}
    (found : latestRow s caller id = some old) : old ∈ s.revisions.newest := by
  simp only [latestRow, Hist.findNewest?] at found
  exact List.mem_of_find?_eq_some found

theorem mem_of_coalescingRow {s : State} {caller : String} {keys : Keys} {old : Row}
    (found : coalescingRow s caller keys = some old) : old ∈ s.revisions.newest := by
  simp only [coalescingRow, FvapiProof.Store.Hist.find?_eq] at found
  rw [newest_eq]
  exact List.mem_reverse.mpr (List.mem_of_find?_eq_some found)

/-- A proposal's NEW revisions: none, or one whose attempts (newest first) are empty with no
command attempt, or the command's appended attempt (if any) over an OLD revision's attempts. -/
def RowsEffect (s : State) (c : Command) (rows : List Row) : Prop :=
  rows = [] ∨ ∃ row, rows = [row] ∧
    ((row.attempts.newest = [] ∧ commandAttempt c = none) ∨
      ∃ old ∈ s.revisions.newest,
        row.attempts.newest = (commandAttempt c).toList ++ old.attempts.newest)

theorem propose_rows {s : State} {c : Command} {facts : Facts} {ids : Selection}
    {next : State} {r : Result} (ok : Fvapi.Store.propose s c facts ids = .ok (next, r)) :
    ∃ rows, next.revisions = s.revisions ++ rows ∧ RowsEffect s c rows := by
  simp only [Fvapi.Store.propose] at ok
  -- each peel clears the bound equation (no stale copy: the admit arm names the newest two)
  repeat' (first
    | split at ok
    | (have peeled := FvapiProof.Store.StartupSound.bind_ok.mp ok
       clear ok
       obtain ⟨_, _, ok⟩ := peeled))
  all_goals (try simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok)
  all_goals (try obtain ⟨rfl, -⟩ := ok)
  -- tactic-level alternatives alone: a nested `by` logs its error instead of failing `first`
  all_goals first
    | exact ⟨[], (FvapiProof.Store.Hist.pushMany_nil _).symm, .inl rfl⟩
    | exact ⟨_, rfl, .inr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩⟩
    | (refine ⟨_, rfl, .inr ⟨_, rfl, .inr ?_⟩⟩
       -- the base row = a natural metavariable, assigned by the membership step's `assumption`
       constructor
       constructor
       · first
          | (apply mem_of_latestRow; apply FvapiProof.Store.K7Step.require_eq_ok.mp; assumption)
          | (apply mem_of_coalescingRow; assumption)
       · first
          | rfl
          | exact newest_option _ _)
    -- `admit`: the loop has split `match request.row`; its rows = the bind's `pure` (none | one)
    | (rename_i rows found
       simp only [pure, Except.pure, Except.ok.injEq] at found
       subst found
       first
        | exact ⟨[], (FvapiProof.Store.Hist.pushMany_nil _).symm, .inl rfl⟩
        | (refine ⟨_, rfl, .inr ⟨_, rfl, .inr ?_⟩⟩
           constructor
           constructor
           · apply mem_of_latestRow
             apply FvapiProof.Store.K7Step.require_eq_ok.mp
             assumption
           · exact newest_option _ _))
    | cases ok

/-! ### The equality -/

theorem take_reverse_append {α : Type} (rows : List α) (rest : List α) :
    (rows.reverse ++ rest).take rows.length = rows.reverse := by
  rw [← List.length_reverse (as := rows), List.take_left]

theorem foldl_max_le {M : Nat} : ∀ (l : List Attempt) (m : Nat),
    (∀ a ∈ l, a.number ≤ M) → m ≤ M → l.foldl (fun n a => max n a.number) m ≤ M
  | [], _, _, hm => hm
  | a :: l, _, h, hm => foldl_max_le l _ (fun b mb => h b (List.mem_cons_of_mem a mb))
      (Nat.max_le.mpr ⟨hm, h a (List.mem_cons_self ..)⟩)

theorem le_foldl_max : ∀ (l : List Attempt) (m : Nat), m ≤ l.foldl (fun n a => max n a.number) m
  | [], _ => Nat.le_refl _
  | a :: l, m => Nat.le_trans (Nat.le_max_left m a.number) (le_foldl_max l _)

theorem overflowingNew_eq {s next : State} {c : Command} {facts : Facts} {ids : Selection}
    {r : Result} (valid : (FvapiSpec.StoreModel.toState s).Valid)
    (ok : Fvapi.Store.propose s c facts ids = .ok (next, r)) :
    overflowingNew s next c = Fvapi.Store.overflowing next c := by
  obtain ⟨rows, hrev, effect⟩ := propose_rows ok
  have hnew : next.revisions.newest = rows.reverse ++ s.revisions.newest := by
    rw [newest_eq next.revisions, hrev, newest_eq s.revisions]
    simp
  have hk : newCount s next = rows.length := by
    simp only [newCount, hrev, FvapiProof.Store.Hist.length_eq,
      FvapiProof.Store.Hist.append_eq, FvapiProof.Store.Hist.toList_pushMany,
      List.length_append]
    omega
  have bounded := fun x (m : x ∈ s.revisions.newest) => old_bounds valid m
  -- each frozen walk = its NEW part: the OLD part is false
  have split : ∀ p : Row → Bool, (∀ x ∈ s.revisions.newest, p x = false) →
      next.revisions.any p = rows.any p := by
    intro p old
    have none : s.revisions.newest.any p = false :=
      List.any_eq_false.mpr fun x m => by simp [old x m]
    simp only [Hist.any, hnew, List.any_append, List.any_reverse, none, Bool.or_false]
  have walk : ∀ p : Row → Bool, (∀ x ∈ s.revisions.newest, p x = false) →
      anyFirst p (newCount s next) next.revisions.newest = next.revisions.any p := by
    intro p old
    rw [split p old, anyFirst_eq, hk, hnew, take_reverse_append, List.any_reverse]
  have hrevision := walk (fun row => Decidable.decide (maxNumber < row.revision))
    fun x m => decide_eq_false (Nat.not_lt.mpr (bounded x m).revision)
  have hcount := walk (fun row => Decidable.decide (maxNumber < row.count))
    fun x m => decide_eq_false (Nat.not_lt.mpr (bounded x m).count)
  have hlength := walk (fun row => Decidable.decide (maxNumber < row.attempts.length))
    fun x m => decide_eq_false (Nat.not_lt.mpr (bounded x m).length)
  have oldCount : ∀ x ∈ s.revisions.newest, attemptCount x.attempts ≤ maxNumber := fun x m =>
    foldl_max_le _ 0 (fun a ma => ((bounded x m).attempts a ma).1) (Nat.zero_le _)
  have hnumber : appendedAny (fun a => Decidable.decide (maxNumber < a.number))
      (newCount s next) next.revisions.newest c =
      next.revisions.any (fun row => Decidable.decide (maxNumber < attemptCount row.attempts)) := by
    rw [split _ fun x m => decide_eq_false (Nat.not_lt.mpr (oldCount x m)), hk, hnew]
    rcases effect with rfl | ⟨row, rfl, ⟨fresh, none⟩ | ⟨old, oldMem, attempts⟩⟩
    · simp only [List.reverse_nil, List.nil_append, List.length_nil, List.any_nil]
      cases hs : s.revisions.newest <;> simp [appendedAny, appendedCount, anyFirst]
    · simp [appendedAny, appendedCount, none, anyFirst, attemptCount, fresh]
    · cases hc : commandAttempt c with
      | none =>
        simp only [hc, Option.toList_none, List.nil_append] at attempts
        have rest := oldCount old oldMem
        have fold : Decidable.decide (maxNumber < attemptCount row.attempts) = false := by
          simp only [attemptCount, attempts]
          exact decide_eq_false (Nat.not_lt.mpr rest)
        simp [appendedAny, appendedCount, hc, fold, anyFirst]
      | some a =>
        simp only [hc, Option.toList_some, List.singleton_append] at attempts
        have bound := fun b (mb : b ∈ old.attempts.newest) => ((bounded old oldMem).attempts b mb).1
        have fold : Decidable.decide (maxNumber < attemptCount row.attempts) =
            Decidable.decide (maxNumber < a.number) := by
          simp only [attemptCount, attempts, List.foldl_cons]
          by_cases big : maxNumber < a.number
          · rw [decide_eq_true big, decide_eq_true (Nat.lt_of_lt_of_le big
              (Nat.le_trans (Nat.le_max_right 0 a.number) (le_foldl_max _ _)))]
          · rw [decide_eq_false big, decide_eq_false (Nat.not_lt.mpr (foldl_max_le _ _ bound
              (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.not_lt.mp big⟩)))]
        simp [appendedAny, appendedCount, hc, attempts, anyFirst_one, fold]
  have hversion : appendedAny (fun a => Decidable.decide (maxNumber < a.version))
      (newCount s next) next.revisions.newest c =
      next.revisions.any (fun row => row.attempts.any fun a =>
        Decidable.decide (maxNumber < a.version)) := by
    rw [split _ fun x m => by
      simp only [Hist.any, List.any_eq_false]
      intro a ma
      simp [Nat.not_lt.mpr ((bounded x m).attempts a ma).2], hk, hnew]
    rcases effect with rfl | ⟨row, rfl, ⟨fresh, none⟩ | ⟨old, oldMem, attempts⟩⟩
    · simp only [List.reverse_nil, List.nil_append, List.length_nil, List.any_nil]
      cases hs : s.revisions.newest <;> simp [appendedAny, appendedCount, anyFirst]
    · simp [appendedAny, appendedCount, none, anyFirst, Hist.any, fresh]
    · have rest : old.attempts.newest.any (fun a => Decidable.decide (maxNumber < a.version)) =
          false := List.any_eq_false.mpr fun b mb => by
        simp [Nat.not_lt.mpr ((bounded old oldMem).attempts b mb).2]
      cases hc : commandAttempt c with
      | none =>
        simp only [hc, Option.toList_none, List.nil_append] at attempts
        simp [appendedAny, appendedCount, hc, anyFirst, Hist.any, attempts, rest]
      | some a =>
        simp only [hc, Option.toList_some, List.singleton_append] at attempts
        simp [appendedAny, appendedCount, hc, anyFirst, Hist.any, attempts, rest]
  simp only [overflowingNew, Fvapi.Store.overflowing, hrevision, hcount, hlength, hnumber,
    hversion]
  -- the two `match c` sides = distinct matcher constants of one case split
  cases c <;> rfl

end FvapiProof.Store.A4Overflow
