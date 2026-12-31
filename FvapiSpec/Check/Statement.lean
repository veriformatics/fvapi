import FvapiKit
import Lean.Expr

/-! What a certificate's theorem says (`docs/contracts/U10-check.md` C2, H4): its type read as Lean
reads a term, for the few constants that it may name. Each constant of Lean's own + of the kit
stands for itself, the checker's name for a function that is given, an application for that
function's value; every other term has no reading here. -/
namespace FvapiSpec.Check

open Lean (Expr Level Name)
open FvapiKit (Chunk Value Verdict)

/-- The types that such a theorem speaks of. -/
inductive Ty where
  | nat | bool | int | chunk | value | verdict | bytes | prop
  | list (one : Ty)
  | pair (left right : Ty)
  | arrow (from' to : Ty)
  deriving DecidableEq

abbrev Ty.Meaning : Ty → Type
  | .nat => Nat
  | .bool => Bool
  | .int => Int
  | .chunk => Chunk
  | .value => Value
  | .verdict => Verdict
  | .bytes => ByteArray
  | .prop => Prop
  | .list one => List one.Meaning
  | .pair left right => left.Meaning × right.Meaning
  | .arrow from' to => from'.Meaning → to.Meaning

/-- Something of one of these types. -/
abbrev Thing := (type : Ty) × type.Meaning

/-- The type that a term names. -/
def type? : Expr → Option Ty
  | .const ``Nat [] => some .nat
  | .const ``Chunk [] => some .chunk
  | .const ``Value [] => some .value
  | .const ``Verdict [] => some .verdict
  | .app (.const ``List [.zero]) one => (type? one).map .list
  | .app (.app (.const ``Prod [.zero, .zero]) left) right => do
    return .pair (← type? left) (← type? right)
  | _ => none

/-- A constant that takes neither universe levels nor types. -/
def constant : Name → Option Thing
  | ``Bool.true => some ⟨.bool, true⟩
  | ``Bool.false => some ⟨.bool, false⟩
  | ``Int.ofNat => some ⟨.arrow .nat .int, Int.ofNat⟩
  | ``Int.negSucc => some ⟨.arrow .nat .int, Int.negSucc⟩
  | ``Chunk.mk => some ⟨.arrow .nat (.arrow .nat .chunk), Chunk.mk⟩
  | ``Value.null => some ⟨.value, Value.null⟩
  | ``Value.bool => some ⟨.arrow .bool .value, Value.bool⟩
  | ``Value.int => some ⟨.arrow .int .value, Value.int⟩
  | ``Value.str => some ⟨.arrow (.list .nat) .value, Value.str⟩
  | ``Value.arr => some ⟨.arrow (.list .value) .value, Value.arr⟩
  | ``Value.obj => some ⟨.arrow (.list (.pair (.list .nat) .value)) .value, Value.obj⟩
  | ``Verdict.accept => some ⟨.verdict, Verdict.accept⟩
  | ``Verdict.reject => some ⟨.verdict, Verdict.reject⟩
  | ``FvapiKit.input => some ⟨.arrow (.list .chunk) .bytes, FvapiKit.input⟩
  | _ => none

/-- A function's value, where the argument is of the type that it takes. -/
def applied : Thing → Thing → Option Thing
  | ⟨.arrow from' to, function⟩, ⟨type, argument⟩ =>
    if same : type = from' then some ⟨to, function (same ▸ argument)⟩ else none
  | _, _ => none

/-- What a term says where the constant `checker` is `function`. -/
def meaning (checker : Name) (function : ByteArray → Verdict × Value) : Expr → Option Thing
  | .lit (.natVal n) => some ⟨.nat, n⟩
  | .const name [] =>
    if name = checker then some ⟨.arrow .bytes (.pair .verdict .value), function⟩ else constant name
  | .app (.const ``List.nil [.zero]) one => (type? one).map fun one => ⟨.list one, []⟩
  | .app (.const ``List.cons [.zero]) one => (type? one).map fun one =>
    ⟨.arrow one (.arrow (.list one) (.list one)), List.cons⟩
  | .app (.const ``Eq [.succ .zero]) one => (type? one).map fun one =>
    ⟨.arrow one (.arrow one .prop), Eq⟩
  | .app (.app (.const ``Prod.mk [.zero, .zero]) left) right => do
    let left ← type? left
    let right ← type? right
    return ⟨.arrow left (.arrow right (.pair left right)), Prod.mk⟩
  | .app f a => do applied (← meaning checker function f) (← meaning checker function a)
  | _ => none

/-- H4: the theorem of a certificate says: this checker, whatever function it is, gives this answer
for these very bytes. (A checker has a type that none of the constants above has: C1.) -/
def States (statement : Name → ByteArray → Verdict → Value → Expr) : Prop :=
  ∀ (checker : Name) (function : ByteArray → Verdict × Value) (bytes : ByteArray)
    (said : Verdict) (output : Value), constant checker = none →
      meaning checker function (statement checker bytes said output) =
        some ⟨.prop, function bytes = (said, output)⟩

end FvapiSpec.Check
