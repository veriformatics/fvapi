import FvapiLean.Digest.Encode
import Lean.Data.Json

/-! The 77 conformance vectors of `docs/digest-sd1/` through the shipped encoder: every raw
encoding, node hash, statement digest and typed failure equals the recorded value. -/

open Lean FvapiLean.Digest

namespace DigestVectors

/-- The hash that `fvapi-digest` passes. -/
private abbrev H := Fvapi.Hash.sha256

private def at! (j : Json) (i : Nat) : Except String Json := j.getArrVal? i

partial def nameOf (j : Json) : Except String Name := do
  match ← (← at! j 0).getStr? with
  | "anonymous" => return .anonymous
  | "str" => return .str (← nameOf (← at! j 1)) (← (← at! j 2).getStr?)
  | "num" => return .num (← nameOf (← at! j 1)) (← (← at! j 2).getNat?)
  | other => throw s!"name constructor {other}"

partial def levelOf (j : Json) : Except String Level := do
  match ← (← at! j 0).getStr? with
  | "zero" => return .zero
  | "succ" => return .succ (← levelOf (← at! j 1))
  | "max" => return .max (← levelOf (← at! j 1)) (← levelOf (← at! j 2))
  | "imax" => return .imax (← levelOf (← at! j 1)) (← levelOf (← at! j 2))
  | "param" => return .param (← nameOf (← at! j 1))
  | "mvar" => return .mvar ⟨`m⟩
  | other => throw s!"level constructor {other}"

def infoOf (j : Json) : Except String BinderInfo := do
  match ← j.getStr? with
  | "default" => return .default
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instImplicit" => return .instImplicit
  | other => throw s!"binder info {other}"

def labelOf (j : Json) : Except String Name :=
  match j.getStr? with
  | .ok s => return .mkSimple s
  | .error _ => nameOf j

partial def exprOf (j : Json) : Except String Expr := do
  let part := at! j
  match ← (← part 0).getStr? with
  | "bvar" => return .bvar (← (← part 1).getNat?)
  | "sort" => return .sort (← levelOf (← part 1))
  | "const" =>
    return .const (← nameOf (← part 1)) (← (← (← part 2).getArr?).toList.mapM levelOf)
  | "app" => return .app (← exprOf (← part 1)) (← exprOf (← part 2))
  | "lam" =>
    return .lam (← labelOf (← part 1)) (← exprOf (← part 2)) (← exprOf (← part 3))
      (← infoOf (← part 4))
  | "forall" =>
    return .forallE (← labelOf (← part 1)) (← exprOf (← part 2)) (← exprOf (← part 3))
      (← infoOf (← part 4))
  | "let" =>
    return .letE (← labelOf (← part 1)) (← exprOf (← part 2)) (← exprOf (← part 3))
      (← exprOf (← part 4)) (← (← part 5).getBool?)
  | "nat" => return .lit (.natVal (← (← part 1).getNat?))
  | "string" => return .lit (.strVal (← (← part 1).getStr?))
  | "proj" => return .proj (← nameOf (← part 1)) (← (← part 2).getNat?) (← exprOf (← part 3))
  | "mdata" => return .mdata {} (← exprOf (← part 2))
  | "fvar" => return .fvar ⟨`x⟩
  | "mvar" => return .mvar ⟨`m⟩
  | other => throw s!"expression constructor {other}"

def causeName : Refusal → String
  | .exprFVar => "expr_fvar"
  | .exprMVar => "expr_mvar"
  | .levelMVar => "level_mvar"
  | .looseBVar => "loose_bvar"
  | .unboundLevel => "unbound_universe_parameter"
  | .duplicateLevel => "duplicate_universe_parameter"

/-- An answer's digest. A macro, not a function: a function would take the plain recursion's value,
the answer's type index, as an argument. -/
macro "value% " t:term:max : term =>
  `(match $t:term with | .ok x _ => some x | _ => (none : Option ByteArray))

/-- The answer is the limit's own, not a refusal. -/
macro "tooLarge% " t:term:max : term =>
  `(match $t:term with | .tooLarge => true | _ => false)

/-- An answer in the vectors' spelling. -/
macro "answer% " t:term:max : term =>
  `(match $t:term with
    | .ok x _ => Fvapi.Hash.hex x
    | .refused r _ => "error " ++ causeName r
    | .tooLarge => "error too_large")

/-- The shipped encoder's answer for one vector row. -/
def compute (row : Json) : Except String String := do
  let tree ← row.getObjVal? "tree"
  let us ← match row.getObjVal? "params" with
    | .ok params => (← params.getArr?).toList.mapM nameOf
    | .error _ => pure []
  let depth := (row.getObjValAs? Nat "depth").toOption.getD 0
  match ← row.getObjValAs? String "family" with
  | "unsigned" => return Fvapi.Hash.hex (pushNat .empty (← tree.getNat?))
  | "string" => return Fvapi.Hash.hex (pushString .empty (← tree.getStr?))
  | "name" => return Fvapi.Hash.hex (name H (← nameOf tree))
  | "level" => return answer% (goLevel H us {} (← levelOf tree) 1 {}).1
  | "expr" => return answer% (goExpr H us {} (← exprOf tree) depth 1 {}).1
  | "statement" =>
    match statement H us (← exprOf tree) with
    | .ok x _ => return text x
    | .refused r _ => return "error " ++ causeName r
    | .tooLarge => return "error too_large"
  | other => throw s!"family {other}"

/-- The recorded answer of one row. -/
def recorded (row : Json) : Except String String := do
  match ← row.getObjValAs? String "status" with
  | "ok" =>
    match row.getObjValAs? String "bytes_hex" with
    | .ok bytes => return bytes
    | .error _ => row.getObjValAs? String "digest"
  | _ => return "error " ++ (← row.getObjValAs? String "cause")

def rows (path : String) : IO (Array Json) := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept (json.getObjValAs? (Array Json) "vectors")

/-! ## Shared terms + limits -/

/-- `levels` applications of a term to itself: a tree of 2^levels leaves, levels + 1 objects. -/
@[noinline] def doubled (leaf : Expr) : Nat → Expr
  | 0 => leaf
  | n + 1 => let e := doubled leaf n; .app e e

/-- Its hash by the encoding's own rule. -/
def doubledHash (leaf : ByteArray) : Nat → ByteArray
  | 0 => leaf
  | n + 1 => let h := doubledHash leaf n; node H exprDomain 3 (h ++ h)

/-- Named checks: a shared term costs its objects, never its tree; two separate copies are one
object after sharing; each limit admits its bound and refuses one below. -/
def shared : List (String × Bool) := Id.run do
  let leaf := Expr.const `A []
  let leafHash := node H exprDomain 2 (pushNat (name H `A) 0)
  let n := 5000
  let (answer, memo) := goExpr H [] {} (doubled leaf n) 0 1 {}
  let copies := Expr.app (doubled leaf n) (doubled (.const `A []) n)
  let both := doubledHash leafHash (n + 1)
  let small := doubled leaf 9
  return [("a doubled term's hash", value% answer == some (doubledHash leafHash n)),
    ("a doubled term's visits", memo.visits == 2 * n + 1),
    ("two copies are one object", value% (statement H [] copies) == some (root H [] both)),
    ("the visit limit admits its bound", (value% (statement H [] small { visits := 19 })).isSome),
    ("the visit limit refuses past it", tooLarge% (statement H [] small { visits := 18 })),
    ("the depth limit admits its bound", (value% (statement H [] small { depth := 10 })).isSome),
    ("the depth limit refuses past it", tooLarge% (statement H [] small { depth := 9 })),
    ("the release's own limits", ({} : Limits).visits == 10000000 && ({} : Limits).depth == 10000)]

def run : IO UInt32 := do
  let cases ← rows "docs/digest-sd1/vectors.json"
  let expected ← rows "docs/digest-sd1/vectors.expected.json"
  let mut bad := if cases.size == 77 && expected.size == 77 then 0 else 1
  for (row, want) in cases.zip expected do
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    unless (want.getObjValAs? String "id").toOption == some id do
      IO.println s!"digest vectors: {id}: the files list different cases"
      bad := bad + 1
    let got := match compute row with
      | .ok s => s
      | .error e => s!"unreadable case: {e}"
    let want ← IO.ofExcept (recorded want)
    unless got == want do
      IO.println s!"digest vectors: {id}: got {got}, recorded {want}"
      bad := bad + 1
  for (what, ok) in shared do
    unless ok do
      IO.println s!"digest vectors: {what}: failed"
      bad := bad + 1
  IO.println s!"digest vectors: {cases.size} cases + {shared.length} shared terms, {bad} failed"
  return if bad == 0 then 0 else 1

end DigestVectors

def main : IO UInt32 := DigestVectors.run
