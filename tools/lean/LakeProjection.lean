import Lake
import Lake.Load.Workspace
import Lake.Load.Lean.Elab
import Lake.Load.Lean.Eval
import Lean.Elab.Frontend

open Lean Lake System

private structure CommandInfo where
  stx : Syntax
  bytes : String
  target : Option Name
  constants : Array Name

private structure Parsed where
  env : Environment
  config : LakefileConfig
  header : String
  commands : Array CommandInfo

private structure Request where
  id : String
  roots : Array String
  targets : Array String
  deriving FromJson

private def bytes (text : String) (a b : String.Pos.Raw) : String :=
  String.fromUTF8! (text.toUTF8.extract a.byteIdx b.byteIdx)

private def commandBytes (text : String) (stx : Syntax) : String :=
  bytes text (stx.getPos?.getD 0) (stx.getTailPos?.getD 0)

private partial def firstIdent? (stx : Syntax) : Option Name :=
  if stx.isIdent then some stx.getId else stx.getArgs.findSome? firstIdent?

private def targetName? (stx : Syntax) : Option Name := Id.run do
  if stx.getKind != ``Lake.DSL.leanLibCommand &&
      stx.getKind != ``Lake.DSL.leanExeCommand then return none
  let mut keyword := false
  for arg in stx.getArgs do
    if keyword then return firstIdent? arg
    if arg.isAtom && ["lean_lib", "lean_exe"].contains arg.getAtomVal then keyword := true
  return none

private def allowedCommand (stx : Syntax) : Bool :=
  [``Lake.DSL.packageCommand, ``Lake.DSL.requireDecl, ``Lake.DSL.leanLibCommand,
    ``Lake.DSL.leanExeCommand, ``Lake.DSL.inputFileCommand, ``Lake.DSL.inputDirCommand,
    ``Lake.DSL.targetCommand, ``Lake.DSL.externLibCommand, ``Lean.Parser.Command.declaration,
    ``Lean.Parser.Command.open, ``Lean.Parser.Command.docComment,
    ``Lean.Parser.Command.moduleDoc, ``Lean.Parser.Command.attribute].contains stx.getKind

private partial def allIdents (stx : Syntax) : Array Name :=
  if stx.isIdent then #[stx.getId] else stx.getArgs.flatMap allIdents

private partial def validateSyntax (stx : Syntax) : IO Unit := do
  if stx.getKind == ``Lean.Parser.Term.byTactic then
    throw <| IO.userError "Lake profile: tactic evaluation unsupported"
  if stx.getKind == ``Lean.Parser.Term.attributes then
    unless (allIdents stx).all (· == `default_target) do
      throw <| IO.userError "Lake profile: only default_target attributes supported"
  let token := if stx.isAtom then stx.getAtomVal else if stx.isIdent then stx.getId.toString else ""
  if ["unsafe", "initialize", "include_str", "include_bin", "run_elab", "by_elab",
      "run_tac", "implemented_by", "extern"].contains token then
    throw <| IO.userError s!"Lake profile: effectful syntax {token} unsupported"
  for arg in stx.getArgs do validateSyntax arg

private def localConstants (env : Environment) : Array Name :=
  env.constants.map₂.toList.toArray.map (·.1)

private unsafe def parseConfig (input : String) (root : FilePath) : IO Parsed := do
  let ictx := Parser.mkInputContext input "lakefile.lean"
  let (header, ps, messages) ← Parser.parseHeader ictx
  let imports := Lean.Elab.headerToImports header
  for imp in imports do
    unless ["Lake", "Lean", "Init", "Std"].contains imp.module.getRoot.toString do
      throw <| IO.userError s!"Lake profile: non-toolchain configuration import {imp.module}"
  enableInitializersExecution
  let env ← Lean.importModules (loadExts := true) imports {} 1024
  let env := env.setMainModule `lakefile
  let env := Lake.nameExt.setState env (0, .anonymous)
  let env := Lake.dirExt.setState env (some root)
  let env := Lake.optsExt.setState env (some {})
  let mut state : Lean.Elab.Frontend.State := {
    commandState := Lean.Elab.Command.mkState env messages {}
    parserState := ps, cmdPos := ps.pos }
  let mut commands := #[]
  repeat
    let scope := state.commandState.scopes.head!
    let pmctx := {
      env := state.commandState.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls }
    let (stx, parserState, messages) :=
      Parser.parseCommand ictx pmctx state.parserState state.commandState.messages
    if messages.hasErrors then throw <| IO.userError "Lake profile: command parse failed"
    if Parser.isTerminalCommand stx then break
    unless allowedCommand stx do
      throw <| IO.userError s!"Lake profile: unsupported command kind {stx.getKind}"
    if stx.getKind == ``Lean.Parser.Command.attribute then
      throw <| IO.userError "Lake profile: standalone attributes unsupported"
    validateSyntax stx
    let text := commandBytes input stx
    if stx.getKind == ``Lean.Parser.Command.declaration then
      unless stx.getArgs.any (fun arg => arg.getKind == ``Lean.Parser.Command.definition ||
          arg.getKind == ``Lean.Parser.Command.abbrev) do
        throw <| IO.userError "Lake profile: only def/abbrev helpers are supported"
    let before := localConstants state.commandState.env
    state := { state with
      parserState
      cmdPos := state.parserState.pos
      commandState := { state.commandState with messages } }
    let (_, next) ← (Lean.Elab.Frontend.elabCommandAtFrontend stx).run
      { inputCtx := ictx } |>.run state
    state := next
    if state.commandState.messages.hasErrors then
      for msg in state.commandState.messages.toList do IO.eprintln (← msg.toString)
      throw <| IO.userError "Lake profile: configuration elaboration failed"
    let constants := (localConstants state.commandState.env).filter (!before.contains ·)
    commands := commands.push {
      stx
      bytes := text
      target := targetName? stx
      constants }
  let some config ← (LakefileConfig.loadFromEnv state.commandState.env {}).toBaseIO
    | throw <| IO.userError "Lake profile: config evaluation failed"
  return {
    env := state.commandState.env
    config
    commands
    header := bytes input 0 ps.pos }

private partial def dependencies (env : Environment) (owners : Std.HashMap Name Name)
    (todo : List Name) (seen : NameSet := {}) (targets : NameSet := {}) : NameSet :=
  match todo with
  | [] => targets
  | name :: rest =>
    if seen.contains name then dependencies env owners rest seen targets
    else
      let seen := seen.insert name
      let targets := match owners[name]? with
        | some target => targets.insert target
        | none => targets
      let next := match env.find? name with
        | none => #[]
        | some info =>
          -- Imported code is wholly covered by the runtime identity. Traverse local helpers.
          if env.getModuleIdxFor? name |>.isSome then #[]
          else info.type.getUsedConstants ++
            ((info.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
      dependencies env owners (next.toList ++ rest) seen targets

private def toolchainModule (sysroot : FilePath) (name : Name) : IO Bool := do
  let path := name.components.foldl (fun p n => p / n.toString) (sysroot / "lib" / "lean")
  return ← (path.withExtension "olean").pathExists

private def sourcePath (root : FilePath) (path : FilePath) : IO String := do
  let rel := relPathFrom root path
  if rel.isAbsolute || rel.components.contains ".." then
    throw <| IO.userError s!"Lake profile: input escapes workspace: {path}"
  return rel.toString

private def artifactPaths (lakeDir : FilePath) (files : Array FilePath) : IO (Array String) := do
  let mut paths := #[]
  for file in files do
    let name ← sourcePath lakeDir file
    paths := paths ++ #[name, name ++ ".trace", name ++ ".hash"]
  return paths.qsort (· < ·)

private def moduleArtifacts (mod : Lake.Module) : IO (Array String) :=
  artifactPaths mod.pkg.lakeDir #[mod.oleanFile, mod.oleanServerFile, mod.oleanPrivateFile,
    mod.ileanFile, mod.irSigFile, mod.irFile, mod.traceFile, mod.setupFile, mod.cFile,
    mod.coExportFile, mod.coNoExportFile, mod.bcFile, mod.bcoFile, mod.ltarFile, mod.dynlibFile]

private structure ModuleInfo where
  name : Name
  source : String
  imports : Array Name
  header : String
  owners : Array Name
  artifactPaths : Array String

private partial def importClosure (pkg : Package) (root sysroot : FilePath)
    (todo : List Name) (cache : Std.HashMap Name ModuleInfo) (seen : NameSet := {}) :
    IO (Array ModuleInfo × Std.HashMap Name ModuleInfo) := do
  match todo with
  | [] => return (#[], cache)
  | name :: rest =>
    if seen.contains name then return ← importClosure pkg root sysroot rest cache seen
    let seen := seen.insert name
    let (info?, cache) ← match cache[name]? with
      | some info => pure (some info, cache)
      | none => do
        let importable := pkg.findModule? name
        let target := pkg.findTargetModule? name
        if let (some a, some b) := (importable, target) then
          if a.leanFile != b.leanFile then
            throw <| IO.userError s!"Lake profile: conflicting module source owners: {name}"
        match target <|> importable with
        | none =>
          if ← toolchainModule sysroot name then pure (none, cache)
          else throw <| IO.userError s!"unresolved project import: {name}"
        | some mod =>
          unless ← mod.leanFile.pathExists do
            throw <| IO.userError s!"unresolved project import: {name} ({mod.leanFile})"
          let text ← IO.FS.readFile mod.leanFile
          let (imports, _, messages) ← Lean.Elab.parseImports text mod.leanFile.toString
          if messages.hasErrors then throw <| IO.userError s!"invalid import header: {name}"
          let info : ModuleInfo := {
            name
            source := ← sourcePath root mod.leanFile
            imports := imports.map (·.module)
            header := String.intercalate "\n" (imports.map (toString ∘ (·.module))).toList
            owners := ((importable.map (·.lib.name)).toArray ++
              (target.map (·.lib.name)).toArray).foldl
                (fun acc n => if acc.contains n then acc else acc.push n) #[]
            artifactPaths := ← moduleArtifacts mod }
          pure (some info, cache.insert name info)
    match info? with
    | none => importClosure pkg root sysroot rest cache seen
    | some info =>
      let (tail, cache) ← importClosure pkg root sysroot (info.imports.toList ++ rest) cache seen
      return (#[info] ++ tail, cache)

private partial def keyTargets (pkg : Package) (key : PartialBuildKey) : IO (Array Name) := do
  match key with
  | .facet target _ => keyTargets pkg target
  | .package p =>
    unless p.isAnonymous || p == pkg.baseName || p == pkg.keyName do
      throw <| IO.userError s!"Lake profile: external package key {key} unsupported"
    return pkg.leanLibs.map (·.name) ++ pkg.leanExes.map (·.name)
  | .module name | .packageModule _ name =>
    let some mod := pkg.findTargetModule? name
      | throw <| IO.userError s!"unresolved project import in needs: {name}"
    return #[mod.lib.name]
  | .packageTarget p target =>
    unless p.isAnonymous || p == pkg.baseName || p == pkg.keyName do
      throw <| IO.userError s!"Lake profile: external package key {key} unsupported"
    return #[target]

private partial def keyRoots (pkg : Package) (key : PartialBuildKey) : IO (Array Name) := do
  match key with
  | .facet target _ => keyRoots pkg target
  | .module name | .packageModule _ name => return #[name]
  | .package _ =>
    let mut roots := pkg.leanExes.map (·.root.name)
    for lib in pkg.leanLibs do roots := roots ++ ((← lib.getModuleArray).map (·.name))
    return roots
  | .packageTarget _ name =>
    if let some exe := pkg.findLeanExe? name then return #[exe.root.name]
    if let some lib := pkg.findLeanLib? name then return (← lib.getModuleArray).map (·.name)
    return #[]

private def declaredNeeds (pkg : Package) (name : Name) : IO (Array Name) := do
  let (needs, extra) := match pkg.findLeanLib? name with
    | some lib => (lib.config.needs, lib.config.extraDepTargets)
    | none => match pkg.findLeanExe? name with
      | some exe => (exe.config.needs, exe.config.extraDepTargets)
      | none => (#[], #[])
  let mut result := extra
  for key in needs do result := result ++ (← keyTargets pkg key)
  return result

private def project (root sysroot : FilePath) (parsed : Parsed) (pkg : Package)
    (requests : Array Request) : IO Json := do
  let mut constantOwners : Std.HashMap Name Name := {}
  for cmd in parsed.commands do
    if let some target := cmd.target then
      for name in cmd.constants do constantOwners := constantOwners.insert name target
  let mut globalTargets : NameSet := {}
  for cmd in parsed.commands do
    if cmd.target.isNone then
      globalTargets := globalTargets.union
        (dependencies parsed.env constantOwners cmd.constants.toList)
  let mut inputPaths : Array String := #[]
  for input in pkg.configTargets InputFile.configKind do
    inputPaths := inputPaths.push (← sourcePath root (pkg.dir / input.config.path))
  for input in pkg.configTargets InputDir.configKind do
    inputPaths := inputPaths.push (← sourcePath root (pkg.dir / input.config.path))
  let mut allRoots := #[]
  for exe in pkg.leanExes do
    if ← exe.root.leanFile.pathExists then allRoots := allRoots.push exe.root.name
  for lib in pkg.leanLibs do
    for mod in ← lib.getModuleArray do
      if ← mod.leanFile.pathExists then allRoots := allRoots.push mod.name
  let (allModules, initialCache) ← importClosure pkg root sysroot allRoots.toList {}
  let moduleGraph := allModules.map fun mod => (mod.source, Json.mkObj [
    ("name", toJson mod.name.toString), ("paths", toJson mod.artifactPaths),
    ("imports", toJson (mod.imports.filterMap (fun name =>
      initialCache[name]?.map (·.source)) |>.qsort (· < ·)))])
  let mut cache := initialCache
  let mut executableGraph := #[]
  for exe in pkg.leanExes do
    let roots := if ← exe.root.leanFile.pathExists then [exe.root.name] else []
    let (modules, next) ← importClosure pkg root sysroot roots cache
    cache := next
    executableGraph := executableGraph.push (exe.name.toString, Json.mkObj [
      ("sources", toJson (modules.map (·.source) |>.qsort (· < ·))),
      ("paths", toJson (← artifactPaths pkg.lakeDir #[exe.file]))])
  let mut aggregateGraph := #[]
  for lib in pkg.leanLibs do
    let mut roots := #[]
    for mod in ← lib.getModuleArray do
      if ← mod.leanFile.pathExists then roots := roots.push mod.name
    let (modules, next) ← importClosure pkg root sysroot roots.toList cache
    cache := next
    aggregateGraph := aggregateGraph.push (lib.name.toString, Json.mkObj [
      ("sources", toJson (modules.map (·.source) |>.qsort (· < ·))),
      ("paths", toJson (← artifactPaths pkg.lakeDir
        #[lib.staticLibFile, lib.staticExportLibFile, lib.sharedLibFile]))])
  let graph := Json.mkObj [("modules", Json.mkObj moduleGraph.toList),
    ("executables", Json.mkObj executableGraph.toList),
    ("aggregates", Json.mkObj aggregateGraph.toList)]
  let mut results := #[]
  for request in requests do
    let mut roots := request.roots.map stringToLegalOrSimpleName
    let mut selected := globalTargets
    for target in request.targets do
      let key ← IO.ofExcept (PartialBuildKey.parse target)
      roots := roots ++ (← keyRoots pkg key)
      for name in ← keyTargets pkg key do selected := selected.insert name
    let mut previous := (0, 0)
    let mut modules := #[]
    repeat
      let (current, next) ← importClosure pkg root sysroot roots.toList cache
      modules := current
      cache := next
      for mod in modules do
        for owner in mod.owners do selected := selected.insert owner
      let names := selected.toArray
      if previous == (names.size, modules.size) then break
      previous := (names.size, modules.size)
      for name in names do
        for target in ← declaredNeeds pkg name do
          selected := selected.insert target
          roots := roots ++ (← keyRoots pkg (.packageTarget .anonymous target))
        let needs := match pkg.findLeanLib? name with
          | some lib => lib.config.needs
          | none => match pkg.findLeanExe? name with
            | some exe => exe.config.needs
            | none => #[]
        for key in needs do roots := roots ++ (← keyRoots pkg key)
      for cmd in parsed.commands do
        if cmd.target.any selected.contains then
          selected := selected.union (dependencies parsed.env constantOwners cmd.constants.toList)
    let mut config := parsed.header
    for cmd in parsed.commands do
      if cmd.target.isNone || cmd.target.any selected.contains then
        config := config ++ cmd.bytes ++ "\n"
    let sources := modules.map (·.source) |>.qsort (· < ·)
    let headers := modules.map (fun m => (m.source, toJson m.header))
    let owners := modules.map fun m => (m.source, toJson (m.owners.map toString))
    let value := Json.mkObj [
      ("sources", toJson sources), ("headers", Json.mkObj headers.toList),
      ("owners", Json.mkObj owners.toList), ("lakefile", toJson config),
      ("inputs", toJson (inputPaths.qsort (· < ·))), ("targets", toJson request.targets),
      ("selected_targets", toJson (selected.toArray.map toString |>.qsort (· < ·)))]
    results := results.push (request.id, value)
  return Json.mkObj [("schema", toJson (1 : Nat)), ("requests", Json.mkObj results.toList),
    ("build_graph", graph)]

unsafe def main (args : List String) : IO UInt32 := do
  try
    let sysroot ← Lean.findSysroot
    match args with
    | "--native" :: [requestFile] =>
      let root ← IO.currentDir
      Lean.initSearchPath sysroot
      let lean ← LeanInstall.get sysroot (collocated := true)
      let env ← (Lake.Env.compute (LakeInstall.ofLean lean) lean none).toIO IO.userError
      let load : LoadConfig := { lakeEnv := env, wsDir := root, reconfigure := true }
      let parsed ← parseConfig (← IO.FS.readFile (root / "lakefile.lean")) root
      -- mkPackage evaluates configuration only; recipes never run and no Lake artifacts load.
      let pkg := Lake.mkPackage load parsed.config
      if !pkg.depConfigs.isEmpty then
        throw <| IO.userError "Lake profile: external dependencies need a qualified projection"
      let requests : Array Request ← IO.ofExcept <|
        (Json.parse (← IO.FS.readFile requestFile)) >>= fromJson?
      IO.println (← project root sysroot parsed pkg requests).compress
      return 0
    | [requestFile] =>
      let out ← IO.Process.output {
        cmd := (sysroot / "bin" / "lean").toString
        args := #[s!"--plugin={sysroot / "lib" / "lean" / "libLake_shared.so"}",
          "--run", "tools/lean/LakeProjection.lean", "--native", requestFile] }
      IO.print out.stdout
      IO.eprint out.stderr
      return out.exitCode
    | _ =>
      IO.eprintln "usage: LakeProjection.lean REQUESTS.json"
      return 2
  catch error =>
    IO.eprintln s!"mutation-projection: {error}"
    return 2
