import FvapiLean.Certificate.Statement
import FvapiProof.Check.Text
import FvapiSpec.Check.Statement

/-! H4: the theorem that the maker gives a certificate says what its caller asked. -/
namespace FvapiProof.Check.Statement

open Lean (Expr Name mkConst)
open FvapiKit (Chunk Value Verdict)
open FvapiLean.Certificate FvapiSpec.Check

variable {checker : Name} {function : ByteArray → Verdict × Value}

theorem constant_says {name : Name} {thing : Thing} (other : constant checker = none)
    (this : constant name = some thing) :
    meaning checker function (mkConst name) = some thing := by
  have different : name ≠ checker := by
    rintro rfl
    rw [other] at this
    cases this
  simp [mkConst, meaning, different, this]

/-- Not one of the constants that take their types first. -/
def Plain (f : Expr) : Prop :=
  f ≠ .const ``List.nil [.zero] ∧ f ≠ .const ``List.cons [.zero] ∧ f ≠ .const ``Eq [.succ .zero] ∧
    ∀ left, f ≠ .app (.const ``Prod.mk [.zero, .zero]) left

theorem call_says {f a : Expr} {from' to : Ty} {g : from'.Meaning → to.Meaning}
    {x : from'.Meaning} (called : meaning checker function f = some ⟨.arrow from' to, g⟩)
    (given : meaning checker function a = some ⟨from', x⟩)
    (plain : Plain f := by simp [Plain, mkConst]) :
    meaning checker function (.app f a) = some ⟨to, g x⟩ := by
  obtain ⟨p, q, r, s⟩ := plain
  rw [meaning]
  · simp [called, given, applied]
  all_goals simp_all

theorem known_says (name : Name) {a : Expr} {from' to : Ty} {g : from'.Meaning → to.Meaning}
    {x : from'.Meaning} (other : constant checker = none)
    (this : constant name = some ⟨.arrow from' to, g⟩)
    (given : meaning checker function a = some ⟨from', x⟩) :
    meaning checker function (.app (mkConst name) a) = some ⟨to, g x⟩ :=
  call_says (constant_says other this) given

theorem cons_says {type one rest : Expr} {t : Ty} {x : t.Meaning} {xs : List t.Meaning}
    (typed : type? type = some t) (first : meaning checker function one = some ⟨t, x⟩)
    (others : meaning checker function rest = some ⟨.list t, xs⟩) :
    meaning checker function (cons type one rest) = some ⟨.list t, x :: xs⟩ := by
  refine call_says (from' := .list t) (to := .list t) (g := List.cons x)
    (call_says (from' := t) (to := .arrow (.list t) (.list t)) (g := List.cons) ?_ first) others
  simp [meaning, typed]

theorem nil_says {type : Expr} {t : Ty} (typed : type? type = some t) :
    meaning checker function (nil type) = some ⟨.list t, []⟩ := by
  simp [nil, meaning, typed]

theorem listed_says {α : Type} {type : Expr} {t : Ty} {term : α → Expr} {mean : α → t.Meaning}
    (typed : type? type = some t) (xs : List α)
    (each : ∀ x ∈ xs, meaning checker function (term x) = some ⟨t, mean x⟩) :
    meaning checker function (listed type (xs.map term)) = some ⟨.list t, xs.map mean⟩ := by
  induction xs with
  | nil => exact nil_says typed
  | cons x xs step =>
    exact cons_says typed (each x (.head _)) (step fun y inside => each y (.tail _ inside))

theorem pair_says {a b x y : Expr} {s t : Ty} {u : s.Meaning} {v : t.Meaning}
    (left : type? a = some s) (right : type? b = some t)
    (first : meaning checker function x = some ⟨s, u⟩)
    (second : meaning checker function y = some ⟨t, v⟩) :
    meaning checker function (pair a b x y) = some ⟨.pair s t, (u, v)⟩ := by
  refine call_says (from' := t) (to := .pair s t) (g := Prod.mk u)
    (call_says (from' := s) (to := .arrow t (.pair s t)) (g := Prod.mk) ?_ first) second
  simp [meaning, left, right]

theorem number_says (n : Nat) : meaning checker function (number n) = some ⟨.nat, n⟩ := by
  simp [number, meaning]

theorem truth_says (other : constant checker = none) (b : Bool) :
    meaning checker function (truth b) = some ⟨.bool, b⟩ := by
  cases b <;> exact constant_says other rfl

theorem whole_says (other : constant checker = none) (n : Int) :
    meaning checker function (whole n) = some ⟨.int, n⟩ := by
  cases n with
  | ofNat n => exact known_says ``Int.ofNat other rfl (number_says n)
  | negSucc n => exact known_says ``Int.negSucc other rfl (number_says n)

theorem nat_type : type? nat = some .nat := rfl
theorem value_type : type? value' = some .value := rfl
theorem text_type : type? (list nat) = some (.list .nat) := rfl
theorem member_type : type? member' = some (.pair (.list .nat) .value) := rfl
theorem chunk_type : type? (mkConst ``Chunk) = some .chunk := rfl
theorem verdict_type : type? (mkConst ``Verdict) = some .verdict := rfl
theorem answer_type : type? answer' = some (.pair .verdict .value) := rfl

theorem text_says (codes : List Nat) :
    meaning checker function (text codes) = some ⟨.list .nat, codes⟩ := by
  have := listed_says (checker := checker) (function := function) (t := .nat) (term := number)
    (mean := id) nat_type codes fun n _ => number_says n
  simpa [text] using this

mutual
theorem value_says (other : constant checker = none) : ∀ v : Value,
    meaning checker function (value v) = some ⟨.value, v⟩
  | .null => constant_says other rfl
  | .bool b => known_says ``Value.bool other rfl (truth_says other b)
  | .int n => known_says ``Value.int other rfl (whole_says other n)
  | .str s => known_says ``Value.str other rfl (text_says s)
  | .arr xs => known_says ``Value.arr other rfl (values_say other xs)
  | .obj ms => known_says ``Value.obj other rfl (members_say other ms)
theorem values_say (other : constant checker = none) : ∀ vs : List Value,
    meaning checker function (values vs) = some ⟨.list .value, vs⟩
  | [] => nil_says value_type
  | v :: vs => cons_says value_type (value_says other v) (values_say other vs)
theorem members_say (other : constant checker = none) : ∀ ms : List (List Nat × Value),
    meaning checker function (members ms) = some ⟨.list (.pair (.list .nat) .value), ms⟩
  | [] => nil_says member_type
  | (k, v) :: ms => cons_says member_type
      (pair_says text_type value_type (text_says k) (value_says other v)) (members_say other ms)
end

theorem verdict_says (other : constant checker = none) (v : Verdict) :
    meaning checker function (verdict v) = some ⟨.verdict, v⟩ := by
  cases v <;> exact constant_says other rfl

theorem chunk_says (other : constant checker = none) (one : Chunk) :
    meaning checker function (chunk one) = some ⟨.chunk, one⟩ :=
  call_says (from' := .nat) (to := .chunk) (g := Chunk.mk one.size)
    (known_says ``Chunk.mk other rfl (number_says one.size)) (number_says one.bytes)

/-- The statement over any chunks: this function's value at their bytes. -/
theorem statement_says (other : constant checker = none) (chunks : List Chunk) (said : Verdict)
    (output : Value) :
    meaning checker function (statement checker chunks said output) =
      some ⟨.prop, function (FvapiKit.input chunks) = (said, output)⟩ := by
  have named : meaning checker function (mkConst checker) =
      some ⟨.arrow .bytes (.pair .verdict .value), function⟩ := by
    simp [mkConst, meaning]
  have bytes := listed_says (checker := checker) (function := function) (t := .chunk)
    (term := chunk) (mean := id) chunk_type chunks fun one _ => chunk_says other one
  rw [List.map_id] at bytes
  have left := call_says (from' := .bytes) (to := .pair .verdict .value) (g := function) named
    (known_says ``FvapiKit.input other rfl bytes)
  have right := pair_says verdict_type value_type (verdict_says (function := function) other said)
    (value_says other output)
  refine call_says (from' := .pair .verdict .value) (to := .prop)
    (g := Eq (function (FvapiKit.input chunks)))
    (call_says (from' := .pair .verdict .value) (to := .arrow (.pair .verdict .value) .prop)
      (g := Eq) ?_ left) right
  have := answer_type
  simp [meaning, this]

theorem states : States fun checker bytes =>
    statement checker (Fvapi.Check.chunks bytes.data.toList) := by
  intro checker function bytes said output other
  rw [statement_says other, FvapiProof.Check.cuts]

/-- What the claim is for: a certificate's theorem belongs to one input + one answer alone. -/
theorem statement_binds (other : constant checker = none) {bytes bytes' : ByteArray}
    {said said' : Verdict} {output output' : Value}
    (same : statement checker (Fvapi.Check.chunks bytes.data.toList) said output =
      statement checker (Fvapi.Check.chunks bytes'.data.toList) said' output') :
    bytes = bytes' ∧ said = said' ∧ output = output' := by
  have equal (function : ByteArray → Verdict × Value) :
      (function bytes = (said, output)) = (function bytes' = (said', output')) := by
    have first := states checker function bytes said output other
    have second := states checker function bytes' said' output' other
    simp only [same] at first
    rw [first] at second
    simpa using second
  have answers : (said, output) = (said', output') := by
    have := equal fun _ => (said, output)
    simpa using this
  have inputs : bytes = bytes' := by
    refine Classical.byContradiction fun different => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj answers
    have := equal fun one =>
      if one = bytes then (said, output) else (if said = .accept then .reject else .accept, output)
    cases said <;> simp [Ne.symm different] at this
  simp_all

end FvapiProof.Check.Statement

#print axioms FvapiProof.Check.Statement.states
#print axioms FvapiProof.Check.Statement.statement_binds
