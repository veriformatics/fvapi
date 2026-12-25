import Lean
open Lean

/-! U4A Tier B step 0 (`docs/contracts/U4A-tierb.md` M1 + reversal R-a): statement-closure
manifest. From each root theorem's TYPE: every project constant (root Fvapi, FvapiSpec or
FvapiProof; a private name judged by its user name) its meaning depends on — a definition's type +
body, an inductive's type + constructor types, any other constant's type; theorem bodies (proofs)
are never followed. Per declaration: kind + structural hashes of its type + meaning-bearing body.
Usage: lake env lean --run StatementClosure.lean M1,M2,… ROOT… > manifest.tsv
Rows: `root<TAB>name<TAB>found|missing` per root, then
`decl<TAB>name<TAB>kind<TAB>typeHash<TAB>bodyHash<TAB>userName` sorted; `name` = the full constant
name (a private one keeps its module-qualified form: two modules may hold private declarations
with one user name, e.g. `Fvapi.Store.streamValue`), `userName` = its readable form.
rc 0 = every root found; 1 = a missing root (the manifest still prints); 2 = usage. -/

def userName (n : Name) : Name := (privateToUserName? n).getD n

def isProject (n : Name) : Bool := [`Fvapi, `FvapiSpec, `FvapiProof].contains (userName n).getRoot

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .axiomInfo _ => "ax" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"

/-- The constants a declaration's meaning uses + the hash of its meaning-bearing body ("-" for
none). -/
def meaning (env : Environment) (ci : ConstantInfo) : Array Name × String :=
  match ci with
  | .defnInfo d => (ci.type.getUsedConstants ++ d.value.getUsedConstants, toString d.value.hash)
  | .opaqueInfo o => (ci.type.getUsedConstants ++ o.value.getUsedConstants, toString o.value.hash)
  | .inductInfo i =>
    let ctorTypes := i.ctors.toArray.filterMap fun c => (env.find? c).map (·.type)
    (ci.type.getUsedConstants ++ ctorTypes.flatMap (·.getUsedConstants),
      toString (ctorTypes.foldl (fun h t => mixHash h t.hash) (hash i.ctors)))
  | _ => (ci.type.getUsedConstants, "-")

def main (args : List String) : IO UInt32 := do
  let imports : Array Import := match args.head? with
    | some s => ((s.splitOn ",").filter (· ≠ "")).toArray.map fun m => { module := m.toName }
    | none => #[]
  let roots := (args.drop 1).map String.toName
  if imports.isEmpty || roots.isEmpty then
    IO.eprintln "usage: StatementClosure M1,M2,… ROOT…"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules imports {} (trustLevel := 0)
  let mut missing := 0
  let mut stack : Array Name := #[]
  for r in roots do
    match env.find? r with
    | some _ => IO.println s!"root\t{r}\tfound"; stack := stack.push r
    | none => IO.println s!"root\t{r}\tmissing"; missing := missing + 1
  let mut seen : NameSet := {}
  let mut rows : Array String := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let (uses, body) := meaning env ci
    rows := rows.push s!"decl\t{n}\t{kindOf ci}\t{ci.type.hash}\t{body}\t{userName n}"
    for u in uses do
      if isProject u && !seen.contains u then stack := stack.push u
  for row in rows.qsort (· < ·) do IO.println row
  IO.eprintln s!"statement-closure roots={roots.length} missing={missing} decls={rows.size}"
  return if missing == 0 then 0 else 1
