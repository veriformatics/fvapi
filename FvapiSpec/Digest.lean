import FvapiLean.Digest.Encode
import FvapiSpec.Hash

/-! Reviewed definition of the statement digest `sd1` (`docs/digest-sd1.md`; contract
`docs/contracts/U5-lookup.md` D5 + D9): one equation per row of its table, by direct recursion over
the elaborated type, for any hash function `H` on byte strings. `canon` = what a digest keeps of a
statement; `nodes` + `height` = the measures its limits bound. -/

namespace FvapiSpec.Digest

open Lean

abbrev Bytes := List UInt8

/-- `U(n)`: minimal unsigned LEB128; zero is `00`. -/
def uleb (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: uleb (n / 128)
termination_by n
decreasing_by omega

/-- `B(s)`: the UTF-8 byte count, then the bytes. -/
def str (s : String) : Bytes := uleb s.utf8ByteSize ++ s.toUTF8.data.toList

/-- A family's domain: its ASCII name and a final NUL. -/
def domain (family : String) : Bytes := ("fvapi:sd1:" ++ family).toUTF8.data.toList ++ [0]

/-- Why a term has no digest. -/
inductive Refusal where
  | exprFVar
  | exprMVar
  | levelMVar
  | looseBVar
  | unboundLevel
  | duplicateLevel
  deriving DecidableEq, Repr

section
variable (H : Bytes → Bytes)

/-- A node's hash: domain, tag byte, payload. -/
def node (family : String) (tag : UInt8) (payload : Bytes) : Bytes :=
  H (domain family ++ tag :: payload)

def name : Name → Bytes
  | .anonymous => node H "name" 0 []
  | .str p s => node H "name" 1 (name p ++ str s)
  | .num p n => node H "name" 2 (name p ++ uleb n)

/-- A universe level; a parameter is its index in the ordered list `us`. -/
def level (us : List Name) : Level → Except Refusal Bytes
  | .zero => .ok (node H "level" 0 [])
  | .succ l => do return node H "level" 1 (← level us l)
  | .max a b => do return node H "level" 2 ((← level us a) ++ (← level us b))
  | .imax a b => do return node H "level" 3 ((← level us a) ++ (← level us b))
  | .param n =>
    match us.idxOf? n with
    | some i => .ok (node H "level" 4 (uleb i))
    | none => .error .unboundLevel
  | .mvar _ => .error .levelMVar

/-- The hashes of a constant's universe arguments, in order. -/
def levels (us : List Name) : List Level → Except Refusal Bytes
  | [] => .ok []
  | l :: ls => do return (← level H us l) ++ (← levels us ls)

/-- An expression under `depth` binders. Metadata, binder and let labels, binder info and the let
nondependency flag contribute nothing. -/
def expr (us : List Name) (depth : Nat) : Expr → Except Refusal Bytes
  | .bvar i => if i < depth then .ok (node H "expr" 0 (uleb i)) else .error .looseBVar
  | .sort l => do return node H "expr" 1 (← level H us l)
  | .const n ls => do
    return node H "expr" 2 (name H n ++ uleb ls.length ++ (← levels H us ls))
  | .app f a => do return node H "expr" 3 ((← expr us depth f) ++ (← expr us depth a))
  | .lam _ t b _ => do return node H "expr" 4 ((← expr us depth t) ++ (← expr us (depth + 1) b))
  | .forallE _ t b _ => do
    return node H "expr" 5 ((← expr us depth t) ++ (← expr us (depth + 1) b))
  | .letE _ t v b _ => do
    return node H "expr" 6
      ((← expr us depth t) ++ (← expr us depth v) ++ (← expr us (depth + 1) b))
  | .lit (.natVal n) => .ok (node H "expr" 7 (uleb n))
  | .lit (.strVal s) => .ok (node H "expr" 8 (str s))
  | .proj s i e => do return node H "expr" 9 (name H s ++ uleb i ++ (← expr us depth e))
  | .mdata _ e => expr us depth e
  | .fvar _ => .error .exprFVar
  | .mvar _ => .error .exprMVar

/-- A declaration's statement: its ordered universe labels + its closed elaborated type. -/
def statement (us : List Name) (type : Expr) : Except Refusal Bytes := do
  if us.Nodup then
    return H (domain "statement" ++ uleb us.length ++ (← expr H us 0 type))
  else .error .duplicateLevel

end

/-- The digest's text. -/
def text (digest : Bytes) : List Char := "sd1:".toList ++ FvapiSpec.Hash.hexChars digest

/-! ## What a digest keeps -/

/-- A level with each parameter named by its index in `us`. -/
def canonLevel (us : List Name) : Level → Level
  | .zero => .zero
  | .succ l => .succ (canonLevel us l)
  | .max a b => .max (canonLevel us a) (canonLevel us b)
  | .imax a b => .imax (canonLevel us a) (canonLevel us b)
  | .param n => .param (.num .anonymous ((us.idxOf? n).getD us.length))
  | .mvar m => .mvar m

/-- A term without what the digest leaves out: no metadata, every label anonymous, one binder info,
one nondependency flag, universe parameters by index. -/
def canon (us : List Name) : Expr → Expr
  | .bvar i => .bvar i
  | .sort l => .sort (canonLevel us l)
  | .const n ls => .const n (ls.map (canonLevel us))
  | .app f a => .app (canon us f) (canon us a)
  | .lam _ t b _ => .lam .anonymous (canon us t) (canon us b) .default
  | .forallE _ t b _ => .forallE .anonymous (canon us t) (canon us b) .default
  | .letE _ t v b _ => .letE .anonymous (canon us t) (canon us v) (canon us b) false
  | .lit l => .lit l
  | .proj s i e => .proj s i (canon us e)
  | .mdata _ e => canon us e
  | .fvar f => .fvar f
  | .mvar m => .mvar m

/-! ## The shipped encoder's vocabulary -/

/-- The encoder's hash function on byte lists. -/
def onBytes (H : ByteArray → ByteArray) (bytes : Bytes) : Bytes := (H ⟨bytes.toArray⟩).data.toList

/-- The shipped refusals, one to one with the reviewed ones. -/
def refusal : FvapiLean.Digest.Refusal → Refusal
  | .exprFVar => .exprFVar
  | .exprMVar => .exprMVar
  | .levelMVar => .levelMVar
  | .looseBVar => .looseBVar
  | .unboundLevel => .unboundLevel
  | .duplicateLevel => .duplicateLevel

/-- An answer of the shipped encoder states the result `r`: the same digest or the same refusal. No
answer (a limit) states nothing. -/
def Agrees {v : Except FvapiLean.Digest.Refusal ByteArray} (answer : FvapiLean.Digest.Out v)
    (r : Except Refusal Bytes) : Prop :=
  match answer with
  | .ok digest _ => r = .ok digest.data.toList
  | .refused why _ => r = .error (refusal why)
  | .tooLarge => True

/-- The shipped encoder answered this digest. -/
def Answers {v : Except FvapiLean.Digest.Refusal ByteArray} (answer : FvapiLean.Digest.Out v)
    (digest : ByteArray) : Prop :=
  match answer with
  | .ok x _ => x = digest
  | _ => False

/-- Level nodes, each use counted. -/
def levelNodes : Level → Nat
  | .succ l => levelNodes l + 1
  | .max a b | .imax a b => levelNodes a + levelNodes b + 1
  | _ => 1

/-- Term + level nodes, each use counted. -/
def nodes : Expr → Nat
  | .sort l => levelNodes l + 1
  | .const _ ls => (ls.map levelNodes).sum + 1
  | .app f a => nodes f + nodes a + 1
  | .lam _ t b _ | .forallE _ t b _ => nodes t + nodes b + 1
  | .letE _ t v b _ => nodes t + nodes v + nodes b + 1
  | .proj _ _ e | .mdata _ e => nodes e + 1
  | _ => 1

def levelHeight : Level → Nat
  | .succ l => levelHeight l + 1
  | .max a b | .imax a b => max (levelHeight a) (levelHeight b) + 1
  | _ => 1

/-- Constructor levels from the root, universe levels included. -/
def height : Expr → Nat
  | .sort l => levelHeight l + 1
  | .const _ ls => (ls.map levelHeight).foldr max 0 + 1
  | .app f a => max (height f) (height a) + 1
  | .lam _ t b _ | .forallE _ t b _ => max (height t) (height b) + 1
  | .letE _ t v b _ => max (max (height t) (height v)) (height b) + 1
  | .proj _ _ e | .mdata _ e => height e + 1
  | _ => 1

end FvapiSpec.Digest
