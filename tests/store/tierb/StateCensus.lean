import Lean
open Lean

/-! U4A Tier B step 0 (`docs/contracts/U4A-tierb.md` M3 + reversal R-c): production State
representation census. Over every inductive type of the loaded production modules (root `Fvapi`):
`holder` = a constructor field whose type mentions `Fvapi.Store.State`; `repr` = constructor
fields holding a history container (`List`, `Array`, `Fvapi.Store.Hist`) of ≥ 4 distinct State
history element types (Entry, Origin, Row, Audit, Answer, Event, AnyRecordRef, EntryId) = a
candidate second State representation (S1's `StateRt` shape). Rows sorted:
`holder<TAB>type<TAB>fields` + `repr<TAB>type<TAB>k=<n><TAB>element types`. A census diff vs the
base = R-c input.
Usage: lake env lean --run StateCensus.lean M1,M2,… > census.tsv. rc 0; 2 = usage. -/

def elements : List Name :=
  [`Fvapi.Store.Entry, `Fvapi.Store.Origin, `Fvapi.Store.Row, `Fvapi.Store.Audit,
   `Fvapi.Store.Answer, `Fvapi.Store.Event, `Fvapi.Store.AnyRecordRef, `Fvapi.Store.EntryId]

def containers : List Name := [`List, `Array, `Fvapi.Store.Hist]

def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- The field types of a constructor type after its `params` parameters. -/
partial def fieldTypes (t : Expr) (params : Nat) : List Expr :=
  match t with
  | .forallE _ d b _ => if params > 0 then fieldTypes b (params - 1) else d :: fieldTypes b 0
  | _ => []

/-- The history element types held in a container by field type `t` (head = a container, an
element in its args). -/
def heldElements (t : Expr) : List Name :=
  match t.getAppFn.constName? with
  | some c =>
    if containers.contains c then t.getUsedConstants.toList.filter elements.contains else []
  | none => []

def main (args : List String) : IO UInt32 := do
  let imports : Array Import := match args.head? with
    | some s => ((s.splitOn ",").filter (· ≠ "")).toArray.map fun m => { module := m.toName }
    | none => #[]
  if imports.isEmpty then
    IO.eprintln "usage: StateCensus M1,M2,…"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules imports {} (trustLevel := 0)
  let mut rows : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if (userName n).getRoot != `Fvapi then continue
    let .inductInfo i := ci | continue
    let fields := i.ctors.flatMap fun c => match env.find? c with
      | some cc => fieldTypes cc.type i.numParams
      | none => []
    if fields.any (·.getUsedConstants.contains `Fvapi.Store.State) && n != `Fvapi.Store.State then
      rows := rows.push s!"holder\t{n}\t{fields.length}"
    let held := (fields.flatMap heldElements).eraseDups
    if held.length ≥ 4 then
      let sorted := (held.map toString).toArray.qsort (· < ·) |>.toList
      rows := rows.push s!"repr\t{n}\tk={held.length}\t{sorted}"
  for row in rows.qsort (· < ·) do IO.println row
  IO.eprintln s!"state-census rows={rows.size}"
  return 0
