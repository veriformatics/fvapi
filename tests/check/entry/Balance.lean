import FvapiKit

/-! An entry as the library would have one (synthetic): a document of rows with whole weights is
accepted iff the weights of each row add up to 0; the output = how many rows there are. -/
namespace Balance

open FvapiKit

/-- The member of this name. -/
def member (name : List Nat) : List (List Nat × Value) → Option Value
  | [] => none
  | (key, v) :: rest => bif same key name then some v else member name rest

def wholes : List Value → Option (List Int)
  | [] => some []
  | .int n :: rest => (wholes rest).map (n :: ·)
  | _ => none

/-- `rows`, `weights`. -/
def rowsName : List Nat := [114, 111, 119, 115]
def weightsName : List Nat := [119, 101, 105, 103, 104, 116, 115]

def weights : Value → Option (List Int)
  | .obj ms => match member weightsName ms with
    | some (.arr xs) => wholes xs
    | _ => none
  | _ => none

def each : List Value → Option (List (List Int))
  | [] => some []
  | v :: rest => match weights v, each rest with
    | some row, some rows => some (row :: rows)
    | _, _ => none

/-- The weights that a document holds, row by row. -/
def rows : Value → Option (List (List Int))
  | .obj ms => match member rowsName ms with
    | some (.arr xs) => each xs
    | _ => none
  | _ => none

def isZero (n : Int) : Bool := match n with
  | .ofNat n => n.beq 0
  | .negSucc _ => false

def total : List Int → Int → Int
  | [], sum => sum
  | n :: rest, sum => total rest (Int.add sum n)

def judge : Judge := fun document => match rows document with
  | none => (.reject, .null)
  | some rows =>
    bif rows.all fun row => isZero (total row 0) then
      (.accept, .obj [(rowsName, .int (.ofNat rows.length))])
    else (.reject, .null)

def checker : ByteArray → Verdict × Value := check judge

theorem total_eq (row : List Int) (sum : Int) : total row sum = sum + row.sum := by
  induction row generalizing sum with
  | nil => simp [total]
  | cons n rest ih =>
    rw [total, ih, List.sum_cons, ← Int.add_assoc]
    rfl

theorem isZero_eq {n : Int} (zero : isZero n = true) : n = 0 := by
  cases n with
  | ofNat n => rw [Nat.eq_of_beq_eq_true zero]; rfl
  | negSucc n => cases zero

/-- What `accept` means. -/
theorem sound (input : ByteArray) (accepted : (checker input).1 = .accept) :
    ∃ found, (read (input.data.toList.map UInt8.toNat)).bind rows = some found ∧
      ∀ row ∈ found, row.sum = 0 := by
  unfold checker check told at accepted
  split at accepted
  · next document read =>
    simp only [read, Option.bind_some]
    unfold judge at accepted
    split at accepted
    · cases accepted
    · next found has =>
      refine ⟨found, has, fun row here => ?_⟩
      cases all : found.all fun row => isZero (total row 0) with
      | false => rw [all] at accepted; cases accepted
      | true =>
        have zero := isZero_eq (List.all_eq_true.mp all row here)
        rwa [total_eq, Int.zero_add] at zero
  · cases accepted

end Balance
