import FvapiKit
import Std.Data.TreeMap.Basic
import Std.Sat.CNF.Literal

/-! Checkers that no library should have + ones of an unusual make (`docs/contracts/U10-check.md`
I): for tests alone. -/
namespace Odd

open FvapiKit

def ints (n : Nat) : Value := .arr (List.replicate n (.int 0))

def nested : Nat → Value
  | 0 => .null
  | n + 1 => .arr [nested n]

/-- Over the raw bytes, without the kit's reader. The first byte chooses the answer; from `d` on
it is one that has no canonical text (B2). -/
def raw (input : ByteArray) : Verdict × Value := match input.data.toList.map UInt8.toNat with
  | [97] => (.accept, .null)
  | [98] => (.reject, .obj [([], .int (-9007199254740991)),
      ([97], .str [0, 34, 127, 65535, 1114111])])
  | [99] => (.accept, nested 31)
  | [100] => (.accept, nested 32)
  | [101] => (.accept, .obj [([98], .null), ([97], .null)])
  | [102] => (.accept, .obj [([97], .null), ([97], .null)])
  | [103] => (.accept, .int 9007199254740992)
  | [104] => (.accept, .str [55296])
  | [105] => (.accept, .str [1114112])
  | [106] => (.accept, .str (List.replicate 65537 97))
  | [107] => (.accept, ints 32768)
  | [108] => (.accept, .arr (.int 10 :: List.replicate 32766 (.int 0)))
  | [109] => panic! "a checker that gives up"
  | _ => (.reject, .null)

/-! ## With `Std` + types within types -/

inductive Tree where
  | node (weight : Nat) (children : List Tree)

mutual
def Tree.total : Tree → Nat
  | .node weight children => weight + totals children
def Tree.totals : List Tree → Nat
  | [] => 0
  | one :: rest => one.total + totals rest
end

mutual
def tree : Value → Tree
  | .int (.ofNat n) => .node n []
  | .arr xs => .node 0 (trees xs)
  | _ => .node 1 []
def trees : List Value → List Tree
  | [] => []
  | v :: vs => tree v :: trees vs
end

/-- How many characters a text has, by `Std`'s literals. -/
def counted (names : List Nat) : Nat :=
  ((names.map fun name => Std.Sat.Literal.negate (name, false)).filter (·.2)).length

def wide : ByteArray → Verdict × Value := check fun document => match document with
  | .str names => (.accept, .int (.ofNat (counted names)))
  | other => (.accept, .int (.ofNat (tree other).total))

/-- 22 MB of an export stand behind a tree map: more than a certificate may have (C5). -/
def heavy : ByteArray → Verdict × Value := check fun document => match document with
  | .str names => (.accept, .int (.ofNat
      (names.foldl (fun map name => map.insert name ()) (∅ : Std.TreeMap Nat Unit)).size))
  | _ => (.reject, .null)

/-! ## That a certificate may not rest on -/

theorem vouched : 1 < 2 := by native_decide
def small : { n : Nat // n < 2 } := ⟨1, vouched⟩
def trusting : ByteArray → Verdict × Value := check fun _ => (.accept, .int (.ofNat small.val))

axiom leap (n : Nat) : n < 2
def assumed : ByteArray → Verdict × Value :=
  check fun _ => (.accept, .int (.ofNat (⟨7, leap 7⟩ : { n : Nat // n < 2 }).val))

/-! ## That keeps a kernel busy: of which sort `Field` is it learns behind 2 ^ (1003 - 1000)
numbers, each a greatest common divisor that takes it time + no memory; `caller.py` writes other
numbers in place of 1003 + 251 into the export -/

noncomputable def leaves (depth : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun sum => Nat.gcd (Nat.add (Nat.pow 3 251) sum) (Nat.pow 5 251)) (fun _ below sum =>
    Nat.add (below (Nat.mul 2 sum)) (below (Nat.succ (Nat.mul 2 sum)))) depth
noncomputable def Late : Type 1 := Nat.rec (motive := fun _ => Type 1) Type (fun _ _ => Type)
  (leaves (Nat.sub 1003 1000) 1)
noncomputable def Field : Late := Nat
set_option genSizeOf false in
inductive Slow where
  | one (field : Field)
def busy (_ : ByteArray) : Verdict × Value :=
  have _none : Option Slow := none
  (.accept, .null)

/-! ## That there is no certificate for -/

def another (input : ByteArray) : Bool := input.size == 0
def general.{u} (input : ByteArray) : Verdict × Value :=
  let _ : Type (u + 1) := Type u
  (.accept, .int (.ofNat input.size))

end Odd

def FvapiCertificate.s0 : Nat := 5
def Odd.named : ByteArray → FvapiKit.Verdict × FvapiKit.Value :=
  FvapiKit.check fun _ => (.accept, .int (.ofNat FvapiCertificate.s0))
