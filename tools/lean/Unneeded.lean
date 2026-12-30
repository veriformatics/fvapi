import Lean
open Lean

/-! What no program needs: every command of `Fvapi/Store/**` outside the closure (types, values,
proofs, compiled replacements) of the programs' modules. A version that another one replaces moves
to `FvapiRef/Store/X.lean` in the same change: a mutant of code that no program runs survives
every test. Noncomputable views have no code; `CandidateData.{byteCount, restrict, selectedSize}`
stay, for they read private fields. Prints `FILE:LINE NAME` for each command + a count.
Usage, from the package root after `lake build Fvapi Main`: lake env lean --run
tools/lean/Unneeded.lean [MODULE…] (default: the programs + the engine, which the service calls). -/

/-- Constants that a constant's compiled code, type or proof names. -/
def uses (env : Environment) (csimp : NameMap (Array Name)) (name : Name) : Array Name := Id.run do
  let some info := env.find? name | return #[]
  let mut out := info.type.getUsedConstants
  if let some value := info.value? (allowOpaque := true) then out := out ++ value.getUsedConstants
  if let .defnInfo d := info then out := out ++ d.all.toArray
  if let some impl := Compiler.getImplementedBy? env name then out := out.push impl
  out := out ++ (csimp.find? name).getD #[]
  let unsafeRec := Compiler.mkUnsafeRecName name
  return if env.contains unsafeRec then out.push unsafeRec else out

unsafe def main (args : List String) : IO UInt32 := do
  let roots := if args.isEmpty then [`Main, `Fvapi.Store.Engine] else args.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (roots.toArray.map fun m => { module := m }) {} (loadExts := true)
  let moduleOf (name : Name) : Name :=
    ((env.getModuleIdxFor? name).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous
  let ours (name : Name) : Bool :=
    (moduleOf name).getRoot == `Fvapi || roots.contains (moduleOf name)
  let all := env.constants.map₁.toArray.filter (ours ·.1)
  let mut csimp : NameMap (Array Name) := {}
  -- a command = the outermost range around a constant: a structure with its fields + instances
  let mut ranged : Array (String × Nat × Nat × Name) := #[]
  for (name, info) in all do
    if info.isTheorem && Compiler.hasCSimpAttribute env name then
      if let some (_, .const replaced _, .const run _) := info.type.eq? then
        csimp := csimp.insert replaced #[run, name]
    if let some ranges := declRangeExt.find? (level := .server) env name then
      ranged := ranged.push
        ((moduleOf name).toString, ranges.range.pos.line, ranges.range.endPos.line, name)
  ranged := ranged.qsort fun (m, a, b, x) (n, c, d, y) => m < n || m == n && (a < c || a == c &&
    (d < b || b == d && x.toString.length < y.toString.length))
  let mut commands : Array (String × Nat × Nat × Array Name) := #[]
  for (module, first, last, name) in ranged do
    match commands.back? with
    | some (other, start, stop, names) =>
      if other == module && last <= stop then
        commands := commands.pop.push (other, start, stop, names.push name)
      else commands := commands.push (module, first, last, #[name])
    | none => commands := commands.push (module, first, last, #[name])
  let mut commandOf : NameMap (Array Name) := {}
  for (_, _, _, names) in commands do
    for name in names do commandOf := commandOf.insert name names
  let mut needed : NameSet := {}
  let mut work := (all.filterMap fun (name, _) =>
    if roots.contains (moduleOf name) then some name else none).toList
  while !work.isEmpty do
    let name := work.head!
    work := work.tail!
    unless needed.contains name do
      needed := needed.insert name
      work := (uses env csimp name ++ (commandOf.find? name).getD #[]).foldl (init := work)
        fun work next => if ours next && !needed.contains next then next :: work else work
  let mut left := 0
  for (module, first, _, names) in commands do
    if module.startsWith "Fvapi.Store." && !names.any needed.contains &&
        !names.all (isNoncomputable env ·) then
      left := left + 1
      let name := names[0]!
      IO.println s!"{module.replace "." "/"}.lean:{first} {(privateToUserName? name).getD name}"
  IO.println s!"unneeded={left} of {commands.size} commands"
  return 0
