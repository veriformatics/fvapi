import Lean
open Lean Lean.Compiler.LCNF

/-! Compiled-reach inventory (docs/contracts/U4A-close.md section 4: input of the cost close, no
grade): every function the compiled ROOT of MODULE can call, and what each does with a structure's
fields, so every consumer of a store history or tree is listed. It over-approximates: a call on any
branch counts, whatever its argument.
Usage: lake env lean --run tests/store/tierb/Walks.lean MODULE ROOT, e.g. Fvapi.Store.DevRuntime
Fvapi.Store.DevRuntime.serve. Lines: `root` (reached functions, bodies, names without a body),
`nobody NAME`, `use CONSTRUCTOR FIELD FUNCTION HOW` (HOW = the callee it is handed to, `cases`,
`applied`, `jmp`, `return`), `loop FUNCTION N TYPES` (its calls to itself on one path + the types it
splits: N > 1 = a tree sweep), `call FUNCTION CALLEE`. -/

abbrev PDecl := Lean.Compiler.LCNF.Decl .pure

structure Facts where
  calls : NameSet := {}
  uses : Array (Name × Nat × String) := #[]
  deriving Inhabited

def argVars (args : Array (Arg .pure)) : Array FVarId :=
  args.filterMap fun | .fvar f => some f | _ => none

/-- Calls + uses of structure fields; `fields`: variable → its (constructor, index). -/
partial def visit (env : Environment) (track : Name → Bool) (code : Code .pure)
    (fields : Std.HashMap FVarId (Name × Nat)) (acc : Facts) : Facts := Id.run do
  let mut acc := acc
  let mut fields := fields
  let note (acc : Facts) (v : FVarId) (how : String) : Facts :=
    match fields.get? v with
    | some (s, i) => { acc with uses := acc.uses.push (s, i, how) }
    | none => acc
  match code with
  | .let decl k =>
    match decl.value with
    | .proj t i s _ =>
      if track t then fields := fields.insert decl.fvarId (t, i)
      acc := note acc s s!"proj {t}.{i}"
    | .const f _ args _ =>
      acc := { acc with calls := acc.calls.insert f }
      let ctor := match env.find? f with | some (.ctorInfo _) => true | _ => false
      unless ctor do
        for v in argVars args do acc := note acc v s!"{f}"
    | .fvar f args =>
      if args.isEmpty then
        if let some p := fields.get? f then fields := fields.insert decl.fvarId p
      else
        acc := note acc f "applied"
        for v in argVars args do acc := note acc v "unknown function"
    | _ => pure ()
    return visit env track k fields acc
  | .fun d k _ => return visit env track k fields (visit env track d.value fields acc)
  | .jp d k => return visit env track k fields (visit env track d.value fields acc)
  | .jmp _ args =>
    for v in argVars args do acc := note acc v "jmp"
    return acc
  | .cases c =>
    acc := note acc c.discr s!"cases {c.typeName}"
    for alt in c.alts do
      match alt with
      | .alt ctor ps k _ =>
        let mut inner := fields
        if track c.typeName then
          for h : i in [0:ps.size] do inner := inner.insert ps[i].fvarId (ctor, i)
        acc := visit env track k inner acc
      | .default k => acc := visit env track k fields acc
    return acc
  | .return f => return note acc f "return"
  | .unreach _ => return acc

/-- The most calls into `inside` on one path. -/
partial def pathCalls (inside : NameSet) (code : Code .pure) (jps : Std.HashMap FVarId Nat) :
    Nat :=
  match code with
  | .let decl k =>
    (match decl.value with | .const f _ _ _ => if inside.contains f then 1 else 0 | _ => 0) +
      pathCalls inside k jps
  | .fun d k _ => pathCalls inside d.value jps + pathCalls inside k jps
  | .jp d k => pathCalls inside k (jps.insert d.fvarId (pathCalls inside d.value jps))
  | .jmp f _ => (jps.get? f).getD 0
  | .cases c => c.alts.foldl (fun m alt => Nat.max m (pathCalls inside alt.getCode jps)) 0
  | _ => 0

partial def caseTypes (code : Code .pure) (acc : NameSet) : NameSet :=
  match code with
  | .let _ k => caseTypes k acc
  | .fun d k _ => caseTypes k (caseTypes d.value acc)
  | .jp d k => caseTypes k (caseTypes d.value acc)
  | .cases c => c.alts.foldl (fun m alt => caseTypes alt.getCode m) (acc.insert c.typeName)
  | _ => acc

/-- `unsafe`: `importModules (loadExts := true)` needs `enableInitializersExecution` first. -/
unsafe def main (args : List String) : IO UInt32 := do
  let [modName, rootName] := args | IO.eprintln "usage: Walks MODULE ROOT"; return 2
  let root := rootName.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := modName.toName }] {} (trustLevel := 0) (loadExts := true)
  let mut seen : NameSet := {}
  let mut work : Array Name := #[root]
  let mut facts : Std.HashMap Name (PDecl × Facts) := {}
  let mut missing : NameSet := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    match getDeclCore? env monoExt n with
    | none => unless env.find? n matches some (.ctorInfo _) do missing := missing.insert n
    | some d =>
      let f := match d.value with
        | .code c => visit env (`Fvapi).isPrefixOf c {} {}
        | .extern _ => {}
      facts := facts.insert n (d, f)
      for c in f.calls do unless seen.contains c do work := work.push c
  IO.println s!"root {root}: reached {seen.size} bodies {facts.size} without a body {missing.size}"
  for m in missing do IO.println s!"nobody {m}"
  for (n, _, f) in facts.toList do
    for (s, i, how) in f.uses do IO.println s!"use\t{s}\t{i}\t{n}\t{how}"
  for (n, d, f) in facts.toList do
    if f.calls.contains n then
      if let .code c := d.value then
        let twice := pathCalls (({} : NameSet).insert n) c {}
        IO.println s!"loop\t{n}\t{twice}\t{(caseTypes c {}).toList}"
    for c in f.calls do IO.println s!"call\t{n}\t{c}"
  return if facts.isEmpty then 1 else 0
