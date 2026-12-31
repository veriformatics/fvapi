import Fvapi.Check.Text
import Lean.Expr

/-! What a certificate states (`docs/contracts/U10-check.md` C2), as Lean writes it: the checker's
answer on these very bytes. Form 1 of a certificate: the caller's program writes the same by itself,
so nothing here changes under this form. -/
namespace FvapiLean.Certificate

open Lean
open FvapiKit (Chunk Value Verdict)

def nat : Expr := mkConst ``Nat
def value' : Expr := mkConst ``Value
def number (n : Nat) : Expr := .lit (.natVal n)

def list (type : Expr) : Expr := .app (.const ``List [.zero]) type
def nil (type : Expr) : Expr := .app (.const ``List.nil [.zero]) type
def cons (type one rest : Expr) : Expr :=
  .app (.app (.app (.const ``List.cons [.zero]) type) one) rest
def listed (type : Expr) (items : List Expr) (rest : Expr := nil type) : Expr :=
  items.foldr (cons type) rest

def pair' (a b : Expr) : Expr := .app (.app (.const ``Prod [.zero, .zero]) a) b
def pair (a b x y : Expr) : Expr :=
  .app (.app (.app (.app (.const ``Prod.mk [.zero, .zero]) a) b) x) y

def truth : Bool → Expr
  | true => mkConst ``Bool.true
  | false => mkConst ``Bool.false

def whole : Int → Expr
  | .ofNat n => .app (mkConst ``Int.ofNat) (number n)
  | .negSucc n => .app (mkConst ``Int.negSucc) (number n)

/-- A text: the numbers of its characters. -/
def text (codes : List Nat) : Expr := listed nat (codes.map number)

def member' : Expr := pair' (list nat) value'

mutual
def value : Value → Expr
  | .null => mkConst ``Value.null
  | .bool b => .app (mkConst ``Value.bool) (truth b)
  | .int n => .app (mkConst ``Value.int) (whole n)
  | .str s => .app (mkConst ``Value.str) (text s)
  | .arr xs => .app (mkConst ``Value.arr) (values xs)
  | .obj ms => .app (mkConst ``Value.obj) (members ms)
def values : List Value → Expr
  | [] => nil value'
  | v :: vs => cons value' (value v) (values vs)
def members : List (List Nat × Value) → Expr
  | [] => nil member'
  | (k, v) :: ms => cons member' (pair (list nat) value' (text k) (value v)) (members ms)
end

def chunk (one : Chunk) : Expr :=
  .app (.app (mkConst ``Chunk.mk) (number one.size)) (number one.bytes)

def verdict : Verdict → Expr
  | .accept => mkConst ``Verdict.accept
  | .reject => mkConst ``Verdict.reject

def answer' : Expr := pair' (mkConst ``Verdict) value'
def answer (said : Verdict) (output : Value) : Expr :=
  pair (mkConst ``Verdict) value' (verdict said) (value output)

def equation (type a b : Expr) : Expr :=
  .app (.app (.app (.const ``Eq [.succ .zero]) type) a) b

/-- `checker (FvapiKit.input chunks) = (said, output)`. -/
def statement (checker : Name) (chunks : List Chunk) (said : Verdict) (output : Value) : Expr :=
  equation answer'
    (.app (mkConst checker)
      (.app (mkConst ``FvapiKit.input) (listed (mkConst ``Chunk) (chunks.map chunk))))
    (answer said output)

end FvapiLean.Certificate
