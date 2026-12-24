import Lean.Expr
import Fvapi.Hash.Sha256

/-! The statement digest `sd1` as a plain recursion over byte arrays (`docs/digest-sd1.md`), for any
hash function `H`: the helper passes `Fvapi.Hash.sha256`, an external function that no claim names.
It is the reference that the shipped encoder's memo table is checked against by type (`Encode.lean`)
and is noncomputable: a term shares subterms and this recursion visits each use (2^n for n levels),
so the compiler must refuse any program that could evaluate it. -/

namespace FvapiLean.Digest

open Lean

/-- Why a term has no digest. An elaborated constant meets none of these. -/
inductive Refusal where
  | exprFVar
  | exprMVar
  | levelMVar
  | looseBVar
  | unboundLevel
  | duplicateLevel
  deriving DecidableEq, Repr

/-- `out` + the minimal unsigned LEB128 of `n`. -/
def pushNat (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then out.push (UInt8.ofNat n)
  else pushNat (out.push (UInt8.ofNat (n % 128 + 128))) (n / 128)
termination_by n
decreasing_by omega

/-- `out` + the string's UTF-8 byte count and bytes. -/
def pushString (out : ByteArray) (s : String) : ByteArray :=
  pushNat out s.utf8ByteSize ++ s.toUTF8

def nameDomain : ByteArray := "fvapi:sd1:name".toUTF8.push 0
def levelDomain : ByteArray := "fvapi:sd1:level".toUTF8.push 0
def exprDomain : ByteArray := "fvapi:sd1:expr".toUTF8.push 0
def statementDomain : ByteArray := "fvapi:sd1:statement".toUTF8.push 0

section
variable (H : ByteArray → ByteArray)

/-- A node's hash: domain, tag byte, payload. -/
def node (domain : ByteArray) (tag : UInt8) (payload : ByteArray) : ByteArray :=
  H (domain.push tag ++ payload)

def name : Name → ByteArray
  | .anonymous => node H nameDomain 0 .empty
  | .str p s => node H nameDomain 1 (pushString (name p) s)
  | .num p n => node H nameDomain 2 (pushNat (name p) n)

/-- A statement's root from its type's hash. -/
def root (us : List Name) (x : ByteArray) : ByteArray :=
  H (pushNat statementDomain us.length ++ x)

end

namespace Direct

noncomputable section

variable (H : ByteArray → ByteArray)

def level (us : List Name) : Level → Except Refusal ByteArray
  | .zero => .ok (node H levelDomain 0 .empty)
  | .succ l => level us l >>= fun x => .ok (node H levelDomain 1 x)
  | .max a b => level us a >>= fun x => level us b >>= fun y => .ok (node H levelDomain 2 (x ++ y))
  | .imax a b => level us a >>= fun x => level us b >>= fun y => .ok (node H levelDomain 3 (x ++ y))
  | .param n =>
    match us.idxOf? n with
    | some i => .ok (node H levelDomain 4 (pushNat .empty i))
    | none => .error .unboundLevel
  | .mvar _ => .error .levelMVar

/-- `out` + the levels' hashes. -/
def levels (us : List Name) (out : ByteArray) : List Level → Except Refusal ByteArray
  | [] => .ok out
  | l :: ls => level H us l >>= fun x => levels us (out ++ x) ls

/-- An expression under `depth` binders. -/
def expr (us : List Name) (depth : Nat) : Expr → Except Refusal ByteArray
  | .bvar i => if i < depth then .ok (node H exprDomain 0 (pushNat .empty i)) else .error .looseBVar
  | .sort l => level H us l >>= fun x => .ok (node H exprDomain 1 x)
  | .const n ls =>
    levels H us (pushNat (name H n) ls.length) ls >>= fun x => .ok (node H exprDomain 2 x)
  | .app f a =>
    expr us depth f >>= fun x => expr us depth a >>= fun y => .ok (node H exprDomain 3 (x ++ y))
  | .lam _ t b _ =>
    expr us depth t >>= fun x => expr us (depth + 1) b >>= fun y =>
      .ok (node H exprDomain 4 (x ++ y))
  | .forallE _ t b _ =>
    expr us depth t >>= fun x => expr us (depth + 1) b >>= fun y =>
      .ok (node H exprDomain 5 (x ++ y))
  | .letE _ t v b _ =>
    expr us depth t >>= fun x => expr us depth v >>= fun y => expr us (depth + 1) b >>= fun z =>
      .ok (node H exprDomain 6 (x ++ y ++ z))
  | .lit (.natVal n) => .ok (node H exprDomain 7 (pushNat .empty n))
  | .lit (.strVal s) => .ok (node H exprDomain 8 (pushString .empty s))
  | .proj s i e =>
    expr us depth e >>= fun x => .ok (node H exprDomain 9 (pushNat (name H s) i ++ x))
  | .mdata _ e => expr us depth e
  | .fvar _ => .error .exprFVar
  | .mvar _ => .error .exprMVar

def statement (us : List Name) (type : Expr) : Except Refusal ByteArray :=
  if us.Nodup then expr H us 0 type >>= fun x => .ok (root H us x) else .error .duplicateLevel

end

end Direct

/-- The digest's text. -/
def text (digest : ByteArray) : String := "sd1:" ++ Fvapi.Hash.hex digest

end FvapiLean.Digest
