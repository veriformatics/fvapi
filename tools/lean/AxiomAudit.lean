import Lean
open Lean

/-! Axiom audit (gate stage `axioms`; step `audit` of `tests/store/tierb/c2-check.sh`): import
MODULES (comma list); audit every theorem whose module lies under a PREFIX (default Fvapi,
FvapiRef, FvapiProof, FvapiSpec, FvapiSelf) = the union of axiom closures + each theorem outside
{propext, Classical.choice, Quot.sound}. Required names, each an audited theorem (axioms
printed; absent or not a theorem → `missing`): `+Full.Name` args, every `root` + `theorem` line
of `--m1 FILE` (m1.txt; `theorem` = an acceptance theorem outside the closure manifest) and
column 2 of every `--approved FILE` row (reversal.py's TSV: an approved change names its
equivalence theorem). `--csimp`: every `@[csimp]` theorem of a module under a PREFIX is also a
required name (compiled code runs the replacement its equation licenses, so its axioms bind the
shipped binary); prints `csimp theorems=N`. `--tree`: every Lean file under a PREFIX's directory is
a module the import closure reaches, else `unreached NAME` (no theorem outside it is audited).
Positive controls: `--plant` adds an axiom + a theorem using it (outside 1); `--plant-missing`
requires an undefined name (missing 1).
Usage: lake env lean --run tools/lean/AxiomAudit.lean MODULES [--m1 FILE] [--approved FILE]
[--csimp] [--tree] [--plant] [--plant-missing] [+Name…] [PREFIX…]. rc 0 = outside 0 + missing 0 +
unreached 0; 1 = a finding; 2 = usage. -/

abbrev EnvM := StateM Environment
instance : MonadEnv EnvM where
  getEnv := get
  modifyEnv f := modify f

def tail (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-- `root NAME` + `theorem NAME` lines of m1.txt. -/
def roots (text : String) : List Name :=
  (text.splitOn "\n").filterMap fun l =>
    if l.startsWith "root " then some (tail l 5).toName
    else if l.startsWith "theorem " then some (tail l 8).toName else none

/-- Column 2 of each non-comment approved row (`name<TAB>equivalence theorem<TAB>reason`). -/
def approvedNames (text : String) : List Name :=
  (text.splitOn "\n").filterMap fun l =>
    if l.startsWith "#" then none else
    match l.splitOn "\t" with
    | _ :: thm :: _ => if thm.isEmpty then none else some thm.toName
    | _ => none

/-- The modules whose files lie under PREFIX's directory; PREFIX itself where it is one file. -/
def modulesUnder (dir : Name) : IO (Array Name) := do
  let path : System.FilePath := dir.toString.replace "." "/"
  unless ← path.isDir do return #[dir]
  let files ← path.walkDir
  return files.filterMap fun file => if file.extension != some "lean" then none else
    some ((file.withExtension "").components.foldl .str .anonymous)

partial def parse : List String → Array (String × String) → Option (Array (String × String))
  | [], acc => some acc
  | "--m1" :: f :: rest, acc => parse rest (acc.push ("m1", f))
  | "--approved" :: f :: rest, acc => parse rest (acc.push ("approved", f))
  | "--csimp" :: rest, acc => parse rest (acc.push ("csimp", ""))
  | "--tree" :: rest, acc => parse rest (acc.push ("tree", ""))
  | "--plant" :: rest, acc => parse rest (acc.push ("plant", ""))
  | "--plant-missing" :: rest, acc => parse rest (acc.push ("plant-missing", ""))
  | a :: rest, acc =>
    if a.startsWith "--" then none
    else if a.startsWith "+" then parse rest (acc.push ("name", tail a 1))
    else parse rest (acc.push ("prefix", a))

/-- `unsafe`: `importModules (loadExts := true)` needs `enableInitializersExecution` first. -/
unsafe def main (args : List String) : IO UInt32 := do
  let imports : Array Import := match args.head? with
    | some s => ((s.splitOn ",").filter (· ≠ "")).toArray.map fun m => { module := m.toName }
    | none => #[]
  let opts := (parse (args.drop 1) #[]).getD #[("bad", "")]
  if imports.isEmpty || opts.any (·.1 == "bad") then
    IO.eprintln "usage: AxiomAudit MODULES [--m1 FILE] [--approved FILE] [--csimp] [--tree] \
      [--plant] [--plant-missing] [+Name…] [PREFIX…]"
    return 2
  let mut required : Array Name := #[]
  for (k, v) in opts do
    if k == "name" then required := required.push v.toName
    if k == "m1" then required := required ++ (roots (← IO.FS.readFile v)).toArray
    if k == "approved" then required := required ++ (approvedNames (← IO.FS.readFile v)).toArray
  let plant := opts.any (·.1 == "plant")
  if opts.any (·.1 == "plant-missing") then required := required.push `Fvapi.TierB.plantedMissing
  let given := opts.filterMap fun (k, v) => if k == "prefix" then some v.toName else none
  let prefixes : List Name :=
    if given.isEmpty then [`Fvapi, `FvapiRef, `FvapiProof, `FvapiSpec, `FvapiSelf] else given.toList
  initSearchPath (← findSysroot)
  -- `loadExts`: without it the imported csimp entries never reach `CSimp.ext` (`csimp theorems=0`).
  enableInitializersExecution
  let mut env ← importModules imports {} (trustLevel := 0) (loadExts := true)
  let mut thms : Array Name := #[]
  if plant then
    let ax : Declaration := .axiomDecl
      { name := `plantedAx, levelParams := [], type := mkConst ``False, isUnsafe := false }
    env ← IO.ofExcept ((Environment.addDeclCore env 0 512 ax none).mapError fun _ => "plant axiom")
    let th : Declaration := .thmDecl
      { name := `plantedThm, levelParams := [], type := mkConst ``False,
        value := mkConst `plantedAx }
    env ← IO.ofExcept
      ((Environment.addDeclCore env 0 512 th none).mapError fun _ => "plant theorem")
    thms := thms.push `plantedThm
  let mods := env.header.moduleNames
  let under (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some idx => prefixes.any (·.isPrefixOf mods[idx.toNat]!)
    | none => false
  if opts.any (·.1 == "csimp") then
    let csimps := (Compiler.CSimp.ext.getState env).thmNames.toList.filter under
    IO.println s!"csimp theorems={csimps.length}"
    required := required ++ csimps.toArray
  let mut unreached := 0
  if opts.any (·.1 == "tree") then
    let reached : NameSet := mods.foldl .insert {}
    for m in ← prefixes.toArray.flatMapM modulesUnder do
      unless reached.contains m do
        IO.println s!"unreached {m}"
        unreached := unreached + 1
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if under n then thms := thms.push n
  let collect : EnvM (Array (Name × Array Name)) :=
    thms.mapM fun n => do return (n, ← collectAxioms n)
  let sets := Id.run (collect.run' env)
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut union : NameSet := {}
  let mut outside : Array (Name × Array Name) := #[]
  let mut index : NameMap (Array Name) := {}
  for (n, axs) in sets do
    index := index.insert n axs
    for a in axs do union := union.insert a
    if axs.any (fun a => !allowed.contains a) then outside := outside.push (n, axs)
  let mut missing := 0
  for r in required do
    match index.find? r with
    | some axs => IO.println s!"hit {r} axioms={axs.toList}"
    | none => IO.println s!"missing {r}"; missing := missing + 1
  IO.println (s!"axiom-audit modules={imports.size} theorems={thms.size} " ++
    s!"required={required.size} union={union.toList} outside={outside.size} missing={missing} " ++
    s!"unreached={unreached}")
  for (n, axs) in outside.toList.take 20 do IO.println s!"  outside {n}: {axs}"
  return if outside.isEmpty && missing == 0 && unreached == 0 then 0 else 1
