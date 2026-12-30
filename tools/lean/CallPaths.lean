import Lean

/-! Every `shipped_call_paths` entry of the claim inventory is a function a shipped program runs.
`Inventory.lean` checks that an entry lies in a production module; this check follows what each
program's `main` runs: definition terms, `implemented_by` targets, the unsafe bodies of `partial`
definitions. Without it a claim keeps holding about a reference function after a faster twin has
replaced it in the program. Usage: lake env lean --run CallPaths.lean [claims.json]
(`--reach MODULE claims.json` = one program: two `main`s cannot share an environment). -/

open Lean

/-- Shipped executables (lakefile.lean: fvapi, fvapi-digest), each module with its own `main`. -/
def programs : List String := ["Main", "FvapiLean.DigestMain"]

/-- Entries no program runs yet, each with the unit that calls it. An entry a program does run fails
too, so the list cannot go stale. -/
def pending : List (Name × String) := (`Fvapi.Verify.accepting, "U9") ::
  (`Fvapi.Code.Code.value, "U12") :: (`Fvapi.Code.Code.read, "U9") ::
  (`Fvapi.Code.differences, "U9") :: (`Fvapi.Code.nearest, "U9") ::
  [`Fvapi.Store.Session.SessionOf.begin, `Fvapi.Store.Session.SessionOf.submit,
    `Fvapi.Store.Session.SessionOf.clock, `Fvapi.Store.Session.SessionOf.run,
    `Fvapi.Store.Session.SessionOf.publish, `Fvapi.Store.Session.SessionOf.close,
    `Fvapi.Store.ReadState.view, `Fvapi.Store.ReadPin.list, `Fvapi.Store.ReadPin.first,
    `Fvapi.Store.ReadState.at, `Fvapi.Store.ReadState.place, `Fvapi.Store.ReadState.drop,
    `Fvapi.Store.ReadState.about,
    `Fvapi.Store.Draw.hears, `Fvapi.Lookup.plan, `Fvapi.Lookup.Plan.reply,
    `Fvapi.Lookup.matchesReply, `Fvapi.Lookup.catalogReply, `Fvapi.Lookup.SealedRoot.revision?,
    `Fvapi.Lookup.described].map (·, "U7")

def runs (env : Environment) (n : Name) : Array Name := Id.run do
  let mut uses := match env.find? n with
    | some (.defnInfo d) => d.value.getUsedConstants
    | some (.opaqueInfo o) => o.value.getUsedConstants
    | _ => #[]
  if let some target := Compiler.getImplementedBy? env n then uses := uses.push target
  let unsafeBody := n ++ `_unsafe_rec
  if env.contains unsafeBody then uses := uses.push unsafeBody
  return uses

def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    for u in runs env n do
      unless seen.contains u do stack := stack.push u
  return seen

def callPaths (claims : System.FilePath) : IO (Array (String × Name)) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile claims))
  let mut rows : Array (String × Name) := #[]
  for c in ← IO.ofExcept (j.getObjValAs? (Array Json) "claims") do
    let id ← IO.ofExcept (c.getObjValAs? String "id")
    for p in ← IO.ofExcept (c.getObjValAs? (Array String) "shipped_call_paths") do
      rows := rows.push (id, p.toName)
  return rows

/-- `unsafe`: `importModules (loadExts := true)` needs `enableInitializersExecution` first. -/
unsafe def reached (program : Name) (claims : System.FilePath) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := program }] {} (trustLevel := 0) (loadExts := true)
  unless env.contains `main do throw <| IO.userError s!"{program} has no main"
  let seen := reach env `main
  for (_, p) in ← callPaths claims do
    if seen.contains p then IO.println s!"reached {p}"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  if let ["--reach", program, claims] := args then return ← reached program.toName claims
  let claims : System.FilePath := args.getD 0 "verify/claims.json"
  let rows ← callPaths claims
  let mut seen : List Name := []
  let mut errors : Array String := #[]
  for program in programs do
    let out ← IO.Process.output
      { cmd := "lean", args := #["--run", "tools/lean/CallPaths.lean", "--reach", program,
          claims.toString] }
    if out.exitCode != 0 then errors := errors.push s!"{program}: {out.stderr.trimAscii}"
    for line in out.stdout.splitOn "\n" do
      if line.startsWith "reached " then seen := (line.drop 8).toString.toName :: seen
  if rows.isEmpty then errors := errors.push "no call path in the inventory"
  for (id, p) in rows do
    match pending.lookup p with
    | none => unless seen.contains p do errors := errors.push s!"{id}: no shipped program runs {p}"
    | some unit => if seen.contains p then
        errors := errors.push s!"{id}: {p} runs, its pending entry ({unit}) is stale"
  for (p, _) in pending do
    unless rows.any (·.2 == p) do errors := errors.push s!"pending entry {p} names no call path"
  for e in errors do IO.eprintln s!"call-paths: {e}"
  IO.println (s!"call-paths: {rows.size} entries, {programs.length} programs, " ++
    s!"{pending.length} pending, {errors.size} problems")
  return if errors.isEmpty then 0 else 1
