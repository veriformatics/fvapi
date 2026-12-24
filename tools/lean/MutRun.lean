import FVATest.Mutate.Run

/-! E1: the pinned engine's listing, edit application + diagnostic classification behind one
command line; this file adds no judgment to them. Project facts = an exported build tree the caller
names (contract F1). -/

open Lean System FVA.Mutate

private def readJson (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def field [FromJson α] (j : Json) (key : String) : IO α :=
  IO.ofExcept (j.getObjValAs? α key)

private def emit (value : Json) : IO Unit := do
  IO.println value.compress
  (← IO.getStdout).flush

/-- Project modules resolve in `tree` alone: neither the checkout's build nor an inherited
`LEAN_PATH` takes part. -/
private def searchIn (tree : FilePath) : IO Unit := do
  searchPathRef.set [tree / "build" / "lib" / "lean", (← findSysroot) / "lib" / "lean"]

private def names (json : String) : IO (Array String) :=
  IO.ofExcept (Json.parse json >>= fromJson?)

/-- The Prop-valued definitions of `modules` (never mutated), by module. -/
private def skips (modules : Array String) : IO UInt32 := do
  let mods := modules.map String.toName
  let facts ← loadFacts mods (mods.foldl (·.insert ·) {})
  let mut found : Std.HashMap Name (Array String) := {}
  for c in facts.propDefs.toArray do
    if let some m := facts.moduleOf.get? c then
      found := found.insert m ((found.getD m #[]).push c.toString)
  emit <| Json.mkObj <| found.toList.map fun (m, cs) => (m.toString, toJson (cs.qsort (· < ·)))
  return 0

/-- One file per process: a second frontend import in a process breaks elaboration (Sites.lean). -/
private def listOne (file : String) (skip : Array String) : IO UInt32 := do
  let listing ← listFile file fun n => !skip.contains n.toString
  emit (toJson listing)
  return if listing.errors.isEmpty then 0 else 2

/-- Line ranges + kinds of the declarations of `modules`, from the import closure of `roots` (two
executable roots never load together: each declares `main`). -/
private def ranges (roots modules : Array String) : IO UInt32 := do
  let wanted := modules.foldl (fun s m => s.insert m.toName) {}
  let facts ← loadFacts (roots.map String.toName) wanted
  emit <| Json.mkObj <| facts.ranges.toList.map fun (m, ds) => (m.toString, Json.arr <|
    ds.map fun d =>
      Json.arr #[toJson d.first, toJson d.last, toJson d.kind, toJson d.name.toString])
  return 0

private def factsOf (table : Json) : IO EnvFacts := do
  let mut ranges : Std.HashMap Name (Array DeclRange) := {}
  for (m, rows) in (← IO.ofExcept table.getObj?).toList do
    let rows : Array (Nat × Nat × String × String) ← (← IO.ofExcept rows.getArr?).mapM fun row => do
      match ← IO.ofExcept row.getArr? with
      | #[a, b, k, n] => return (← IO.ofExcept a.getNat?, ← IO.ofExcept b.getNat?,
          ← IO.ofExcept k.getStr?, ← IO.ofExcept n.getStr?)
      | _ => throw <| IO.userError "declaration range"
    ranges := ranges.insert m.toName <| rows.map fun (first, last, kind, name) =>
      { first, last, kind, name := name.toName }
  return { ranges, propDefs := {}, moduleOf := {}, env := ← mkEmptyEnvironment }

private def applyFile (mutant input output : String) : IO Json := do
  let m : Mutant ← IO.ofExcept (fromJson? (← readJson mutant))
  let src ← IO.FS.readFile input
  let mut endPos := 0
  for e in m.edits do
    unless endPos ≤ e.start && e.start ≤ e.stop && e.stop ≤ src.utf8ByteSize do
      throw <| IO.userError "ordered non-overlapping edit bounds"
    endPos := e.stop
  unless !m.edits.isEmpty do throw <| IO.userError "mutant has no edits"
  IO.FS.writeFile output (m.apply src)
  return Json.mkObj [("status", "applied")]

private def verdict (status reason : String) (witness : Json := Json.null) : Json :=
  Json.mkObj [("status", toJson status), ("reason", toJson reason), ("witness", witness)]

private def resultParts : Res → String × String
  | .pass => ("pass", "")
  | .killed k => ("killed", k)
  | .unviable k => ("unviable", k)
  | .downUnviable k => ("downstream-unviable", k)
  | .inconclusive why => ("inconclusive", why)
  | .error why => ("error", why)

/-- The engine reads its context's root + declaration ranges alone on these paths. -/
private def contextOf (root : FilePath) (facts : EnvFacts) : Ctx where
  root := root
  cfg := {
    srcRoots := []
    exeRoots := []
    proofRoots := []
    exes := []
    shared := []
    keyFiles := []
    tests := []
    groups := []
    results := ""
    rulings := ""
    cacheDir := "" }
  graph := { imports := {}, mods := #[] }
  facts := facts
  hashes := {}
  manifest := ""
  self := ""
  proofSet := {}

/-- One error of a mutant's failed build, by the engine's own classifier, + the kind of the command
that holds it: in the mutated module read from the listing, in an unchanged one from the unmutated
tree's facts + text. -/
private def classifyError (j : Json) (m : Mutant) (stage : String) (d : Diag) :
    IO (Res × String) := do
  let root : FilePath := (← field j "sources" : String)
  if d.file == m.file then
    let listing : Listing ← IO.ofExcept (fromJson? (← readJson (← field j "listing")))
    let src ← IO.FS.readFile (root / m.file)
    let job : Job :=
      { m, src, cmds := listing.commands, group := { name := "cell", stages := [stage] } }
    let text := m.apply src
    let at_ := ((FileMap.ofString text).ofPosition ⟨d.line, d.col⟩).byteIdx
    return (classifyHere job text d stage,
      (kindAtOffset listing.commands (origOffset m.edits at_)).getD "unknown")
  let facts ← factsOf (← readJson (← field j "ranges"))
  let kind ← match facts.kindAt (modOfPath d.file) d.line with
    | some (k, _) => pure k
    | none => pure ((scanKind (← IO.FS.readFile (root / d.file)) d.line).getD "unknown")
  return (← classifyDown (contextOf root facts) d stage, kind)

private def rank (status : String) : Nat :=
  (["error", "killed", "unviable", "downstream-unviable"].findIdx? (· == status)).getD 4

/-- A failed build of a mutant. Lake reports independent modules in the order they finish, so the
verdict rests on the first error of every module that failed: one unclassified error = no verdict, a
broken theorem anywhere = a proof kill, else a broken declaration = unviable; ties by file name. -/
private def classifyBuild (j : Json) (stage out : String) : IO Json := do
  let m : Mutant ← field j "mutant"
  let mut first : Array Diag := #[]
  for d in diags out do
    unless first.any (·.file == d.file) do first := first.push d
  let mut chosen : Option (Nat × Json) := none
  for d in first.qsort (·.file < ·.file) do
    let (result, kind) ← classifyError j m stage d
    let (status, why) := resultParts result
    if chosen.all (rank status < ·.1) then
      let witness := Json.mkObj [
        ("class", toJson (if status == "killed" then "proof" else status)), ("stage", toJson stage),
        ("killer", toJson why), ("diagnostic", Json.mkObj [("file", toJson d.file),
          ("line", toJson d.line), ("column", toJson d.col), ("kind", toJson kind)])]
      let decisive := ["killed", "unviable", "downstream-unviable"].contains status
      chosen := some (rank status, verdict status why (if decisive then witness else Json.null))
  return (chosen.map (·.2)).getD <| verdict (if isCrash out then "inconclusive" else "error")
    s!"{stage}: build failed without a located error"

private def classify (request : String) : IO Json := do
  let j ← readJson request
  let stage ← field j "stage"
  let name : String ← field stage "name"
  let kind : String ← field stage "kind"
  let terminal ← field j "terminal"
  let ended : String ← field terminal "kind"
  let rc : Option Int ← field terminal "rc"
  let mutated := !(← field j "mutant" : Json).isNull
  if ended == "launcher-error" then return verdict "setup" "sandbox launcher failed"
  if ended == "timeout" || ended == "resource" then
    return verdict "inconclusive" s!"{name} {ended}"
  let some code := if ended == "exit" then rc else none
    | return verdict "error" "unknown terminal status"
  if code < 0 || code ≥ 128 then return verdict "inconclusive" s!"{name} crash"
  if code == 0 then return verdict "pass" ""
  if !mutated then return verdict "setup" s!"unmutated cell failed: rc {code}"
  if kind == "build" then
    return ← classifyBuild j name (← IO.FS.readFile (← field j "log" : String))
  if kind != "test" then return verdict "error" "unknown stage kind"
  return match code with
    | 1 => verdict "killed" name <| Json.mkObj [("class", "test"), ("stage", toJson name),
        ("diagnostic", Json.null), ("killer", toJson name)]
    | 2 => verdict "setup" s!"{name} rc 2"
    | 3 => verdict "inconclusive" s!"{name} crash"
    | _ => verdict "error" s!"{name}: rc {code}"

/-- One JSON array of words per line in, one JSON object per line out: a process per request would
pay the engine's import each time. -/
private partial def serve : IO UInt32 := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return 0
  let answer ← try
      match (← names line).toList with
      | ["apply", mutant, input, output] => applyFile mutant input output
      | ["classify", request] => classify request
      | _ => throw <| IO.userError "serve: apply MUTANT INPUT OUTPUT | classify REQUEST"
    catch e => pure (verdict "error" (toString e))
  emit answer
  serve

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  try
    match args with
    | ["skips", tree, modules] => searchIn tree; skips (← names modules)
    | ["one", tree, file, skip] => searchIn tree; listOne file (← names skip)
    | ["ranges", tree, roots, modules] => searchIn tree; ranges (← names roots) (← names modules)
    | ["serve"] => serve
    | _ => throw <| IO.userError ("MutRun: skips TREE MODULES | one TREE FILE SKIP | " ++
        "ranges TREE ROOTS MODULES | serve")
  catch e =>
    IO.eprintln s!"mutrun: {e}"
    return 2
