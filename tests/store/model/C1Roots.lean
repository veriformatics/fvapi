import Lean
open Lean IR

/-! E-A40 C1 roots check (law `.claude/rules/c1-roots.md`). Reads the compiled IR of the store
driver (`Lean.IR` decls via `IR.findEnvDecl` = `IR.toIR` of the final impure LCNF that EmitC
prints) and checks, per region row, that at every release point the SUPPORT of every live variable
⊆ the row's declared roots.
- Region = an IR path segment from `start` (a call: inclusive | exclusive; none = function entry)
  to the first `stops` call (release point: the call's args + its continuation are live). R-bound
  allocation = a var bound in the segment by ctor-with-fields | reuse | pap | ap | non-constant
  fap | box | str lit.
- sup(v) = R-bound allocations possibly reachable from v's object (self | inner): ctor/reuse/pap/
  ap/fap args → inner; proj → inner of the source; `set x[i] := y` adds sup y to x as inner and
  FAILS when another live var may denote x's object or contain it (jp actual/formal, reset, the
  same field of the same object; containers = proj parents + ctor/reuse/pap/ap/fap results over an
  argument, closure bounded, overflow fails); jp formals take their actuals' support (each jp
  body walked per jmp site; memo = the full key). A `caseAfter` stop releases at the decision
  (`case`) that follows the call, after the call's operands died.
- Summaries (trust items): `projLike` (result = a sub-object of the args), `freshResult` (result
  holds no arg object), leaf codomains (no pointers), array runtime primitives.
- `ret` inside a region (trap or constant result) = report-only, r := c; the wrapper
  `c1-roots.py` pins every row's release-point counts.
Modes: (default) every row + plants | `--census` (RC census for the IR ↔ C pin) |
`--closure [--plant]` (E1: compiled call graph from `dispatch` + the frames) | `--dump NAME…`. -/

abbrev VSet := Std.HashSet Nat
abbrev SupS := Std.HashSet (Nat × Bool)
abbrev JPs := Std.HashMap Nat (Array Param × FnBody)

def argVars (ys : Array Arg) : Array Nat :=
  ys.filterMap fun | .var x => some x.idx | .erased => none

def exprVars : IR.Expr → Array Nat
  | .ctor _ ys | .fap _ ys | .pap _ ys => argVars ys
  | .reuse x _ _ ys | .ap x ys => #[x.idx] ++ argVars ys
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x =>
    #[x.idx]
  | .lit _ => #[]

def altBody : Alt → FnBody
  | .ctor _ b => b
  | .default b => b

/-- All jdecls + vdecl exprs of a body (indices are unique per decl). -/
partial def collect : FnBody → JPs × Std.HashMap Nat IR.Expr → JPs × Std.HashMap Nat IR.Expr
  | .vdecl x _ e b, (j, d) => collect b (j, d.insert x.idx e)
  | .jdecl i xs v b, (j, d) => collect b (collect v (j.insert i.idx (xs, v), d))
  | .set _ _ _ b, s | .setTag _ _ b, s | .uset _ _ _ b, s | .sset _ _ _ _ _ b, s | .inc _ _ _ _ b, s
  | .dec _ _ _ _ b, s | .del _ b, s => collect b s
  | .case _ _ _ cs, s => cs.foldl (fun s a => collect (altBody a) s) s
  | .ret _, s | .jmp .., s | .unreachable, s => s

/-- Unknown jp target sentinel (fails the row). -/
def unknownJp : Nat := 1000000000

/-- Free vars (liveness); a jmp adds its jp body's free vars minus params (memoized per jp). -/
partial def fvM (jps : JPs) : FnBody → StateM (Std.HashMap Nat VSet) VSet
  | .vdecl x _ e b => return ((← fvM jps b).erase x.idx).insertMany (exprVars e)
  | .jdecl _ _ _ b => fvM jps b
  | .set x _ y b => return ((← fvM jps b).insert x.idx).insertMany (argVars #[y])
  | .setTag x _ b | .del x b | .inc x _ _ _ b | .dec x _ _ _ b => return (← fvM jps b).insert x.idx
  | .uset x _ y b | .sset x _ _ y _ b => return ((← fvM jps b).insert x.idx).insert y.idx
  | .case _ x _ cs => do
    let mut s : VSet := {}
    for a in cs do s := s.insertMany (← fvM jps (altBody a))
    return s.insert x.idx
  | .ret y => return ({} : VSet).insertMany (argVars #[y])
  | .jmp j ys => do
    let base := ({} : VSet).insertMany (argVars ys)
    if let some s := (← get)[j.idx]? then return base.insertMany s
    let some (xs, v) := jps[j.idx]? | return base.insert unknownJp
    let s := xs.foldl (fun s p => s.erase p.x.idx) (← fvM jps v)
    modify (·.insert j.idx s)
    return base.insertMany s
  | .unreachable => return {}

def scalarTy : IRType → Bool
  | .object | .tobject => false
  | _ => true

def leafTypes : List Name :=
  [``Nat, ``Int, ``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Float, ``Float32,
   ``Char, ``String, ``Unit, ``PUnit]

partial def codomain : Lean.Expr → Lean.Expr
  | .forallE _ _ b _ => codomain b
  | .mdata _ e => codomain e
  | e => e

def leafCodomain (env : Environment) (f : Name) : Bool :=
  match env.find? f with
  | some ci => match (codomain ci.type).getAppFn with
    | .const n _ => leafTypes.contains n
    | _ => false
  | none => false

/-- Result = a sub-object of the args or a persistent/scalar default (IR read @ 998df50:
`ir-dump-2.log`): `arrayAt` → `xs` | `List.nil`; `textAt` → `s` | `textAt._closed_0`; `field` → the
member | `Value.null`; each frees `member`'s `Option` cell before returning. -/
def projLike : List Name := [`Fvapi.Store.arrayAt, `Fvapi.Store.textAt, `Fvapi.Store.field]

/-- Result holds no arg object: `DevBudget.admissionBytes` returns `some <Nat arithmetic>` | none
(DevBudget:151–168). -/
def freshResult : List Name := [`Fvapi.Store.DevBudget.admissionBytes]

structure Row where
  id : String
  fn : Name
  start : Option (String × Bool)
  stops : List String
  allow : List (String × List String) := []
  /-- only the start call's result is R-bound (later allocations only carry its support) -/
  single : Bool := false
  /-- calls whose release point is the next `case` (the decision on the call's result) -/
  caseAfter : List String := []

structure Ctx where
  row : Row
  env : Environment
  jps : JPs
  defs : Std.HashMap Nat IR.Expr

structure St where
  inR : Bool
  sup : Std.HashMap Nat SupS := {}
  /-- ctor known from a `case` arm, a ctor/reuse binding or a jmp actual -/
  tags : Std.HashMap Nat Name := {}
  /-- object identity: jp formals + reset share their actual's id -/
  obj : Std.HashMap Nat Nat := {}
  /-- object → objects that may contain it (proj parent; ctor/reuse/pap/ap/fap result over an
  argument) -/
  within : Std.HashMap Nat (List Nat) := {}
  /-- (object, field) → the id of that field's object: projections of one field share an id -/
  fields : Std.HashMap (Nat × Nat) Nat := {}
  /-- a `caseAfter` call seen (callee, its var); the region releases at the next `case` -/
  pending : Option (String × Nat) := none

structure Exit where
  stopVar : Nat
  decision : Bool
  rbound : Array Nat
  liveOuter : Array Nat

structure W where
  steps : Nat := 0
  overflow : Bool := false
  starts : Nat := 0
  fvc : Std.HashMap Nat VSet := {}
  memo : Std.HashSet String := {}
  kinds : Std.HashMap String Nat := {}
  roots : Std.HashMap String Nat := {}
  bad : Std.HashMap String Nat := {}
  stopsHit : Std.HashSet String := {}
  firstExit : Option Exit := none

def budget : Nat := 3000000

def callee? : IR.Expr → Option String
  | .fap f _ | .pap f _ => some f.toString
  | _ => none

def shortS (s : String) : String :=
  (s.replace "_private.Fvapi.Store.DevRuntime.0." "").replace "Fvapi.Store." ""

def short (n : Name) : String := shortS n.toString

def pattern (c : Ctx) (v : Nat) : String :=
  match c.defs[v]? with
  | some (.fap f _) => s!"fap {short f}"
  | some (.pap f _) => s!"pap {short f}"
  | some (.ctor i _) => s!"ctor {short i.name}"
  | some (.reuse _ i _ _) => s!"reuse {short i.name}"
  | some (.ap ..) => "ap"
  | some (.box ..) => "box"
  | some (.lit ..) => "lit"
  | _ => "other"

def innerS (s : SupS) : SupS := s.toList.foldl (fun t (w, _) => t.insert (w, true)) {}

/-- A var whose `self` entry stands for container cells alone (its contents are tracked as separate
inner entries): a consuming conversion may drop it. An opaque call result's `self` also stands for
whatever that call allocated inside, so it is kept. -/
def cellsOnly (c : Ctx) (w : Nat) : Bool :=
  match c.defs[w]? with
  | some (.ctor ..) | some (.reuse ..) => true
  | some (.fap f _) => f == ``Array.mk || f == ``Array.pop || f == ``Array.toList
  | _ => false

/-- Array primitives = trusted runtime summaries (`lean.h:1047–1048`: `lean_array_mk(lean_obj_arg
l)`, `lean_array_to_list(lean_obj_arg a)` consume their arg and copy element pointers; `Array.pop`
updates in place when exclusive, else copies). -/
def supOf (c : Ctx) (st : St) (x : VarId) (ty : IRType) (e : IR.Expr) : SupS :=
  let get (v : Nat) : SupS := st.sup.getD v {}
  let inner (s : SupS) : SupS := s.toList.foldl (fun t (w, _) => t.insert (w, true)) {}
  let args (ys : Array Arg) : SupS := (argVars ys).foldl (fun s v => s.insertMany (get v)) {}
  let innerOnly (ys : Array Arg) : SupS :=
    (args ys).toList.foldl (fun t (w, inn) =>
      if inn || !cellsOnly c w then t.insert (w, true) else t) {}
  let self : SupS := ({} : SupS).insert (x.idx, false)
  if scalarTy ty then {} else
  match e with
  | .ctor i ys =>
    if i.size == 0 && i.usize == 0 && i.ssize == 0 then {} else self.insertMany (inner (args ys))
  | .reuse _ _ _ ys => self.insertMany (inner (args ys))
  | .fap f ys =>
    if ys.isEmpty then {}
    else if f == ``Array.mk || f == ``Array.toList then self.insertMany (innerOnly ys)
    else if f == ``Array.pop then self.insertMany (args ys)
    else if projLike.contains f then inner (args ys)
    else if freshResult.contains f then self
    -- a leaf result holds no pointer but may BE an argument of its own type: keep their support
    else if leafCodomain c.env f then self.insertMany (args ys)
    else self.insertMany (inner (args ys))
  | .pap _ ys => self.insertMany (inner (args ys))
  | .ap y ys => self.insertMany (inner ((args ys).insertMany (get y.idx)))
  | .proj _ y => inner (get y.idx)
  | .reset _ y => get y.idx
  | .box .. | .lit (.str _) => self
  | .lit (.num n) => if n < 2 ^ 62 then {} else self
  | .uproj .. | .sproj .. | .unbox .. | .isShared .. => {}

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

def fvOf (c : Ctx) (b : FnBody) : StateM W VSet := do
  let (s, fvc) := (fvM c.jps b).run (← get).fvc
  modify fun w => { w with fvc }
  return s

def sortStr (s : Std.HashSet String) : List String := (s.toList.toArray.qsort (· < ·)).toList

def release (c : Ctx) (st : St) (kind : String) (allowed : Option (List String)) (instr : FnBody)
    (stopVar : Nat) : StateM W Unit := do
  let live ← fvOf c instr
  modify fun w => { w with kinds := bump w.kinds kind }
  let mut roots : Std.HashSet String := {}
  let mut bad : Std.HashSet String := {}
  if live.contains unknownJp then bad := bad.insert "unknown join point"
  for v in live.toList do
    for (w, inn) in (st.sup.getD v {}).toList do
      let p := pattern c w ++ (if inn then " (inner)" else "")
      let p := if v == w then p else s!"{p} via x_{v}"
      let ok := match allowed with
        | none => true
        | some a => a.contains (pattern c w)
      if ok then roots := roots.insert p else bad := bad.insert p
  if !roots.isEmpty then
    modify fun w => { w with roots := bump w.roots s!"{kind}: {sortStr roots}" }
  if !bad.isEmpty then modify fun w => { w with bad := bump w.bad s!"{kind}: {sortStr bad}" }
  if (← get).firstExit.isNone && (kind.startsWith "stop" || kind.startsWith "decision") then
    let a := allowed.getD []
    let rbound := st.sup.toList.filterMap fun (v, s) =>
      if s.contains (v, false) && !live.contains v && !a.contains (pattern c v) then some v
      else none
    let outer := live.toList.filter fun v => v != unknownJp && (st.sup.getD v {}).isEmpty
    if !rbound.isEmpty then
      modify fun w => { w with
        firstExit := some ⟨stopVar, kind.startsWith "decision", (rbound.toArray.qsort (· < ·)),
          outer.toArray.qsort (· < ·)⟩ }

def tagOf (e : IR.Expr) : Option Name :=
  match e with
  | .ctor i _ | .reuse _ i _ _ => some i.name
  | _ => none

def objOf (st : St) (v : Nat) : Nat := st.obj.getD v v

/-- Vars (other than `x`) that may denote x's object or contain it; `none` = the containment
closure exceeded its bound (the caller fails closed). -/
def aliasesOf (st : St) (x : Nat) : Option (List Nat) := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut work := [objOf st x]
  while !work.isEmpty do
    let o := work.head!
    work := work.tail!
    if seen.contains o then continue
    if seen.size > 4096 then return none
    seen := seen.insert o
    work := st.within.getD o [] ++ work
  let objs := seen.toList
  return some (objs.filter (· != x) ++
    st.obj.toList.filterMap fun (v, ov) => if v != x && objs.contains ov then some v else none)

def memoKey (st : St) (j : Nat) (vars : Array Nat) : String :=
  let one (v : Nat) : String :=
    let s := (st.sup.getD v {}).toList.toArray.qsort
      (fun a b => a.1 < b.1 || (a.1 == b.1 && !a.2 && b.2))
    s!"{v}:{st.tags[v]?}:{objOf st v}:{s.toList}"
  let srt (l : List String) := (l.toArray.qsort (· < ·)).toList
  let par := srt (st.within.toList.map fun (o, qs) => s!"{o}<{srt (qs.map toString)}")
  let fl := srt (st.fields.toList.map fun ((o, i), v) => s!"{o}.{i}={v}")
  s!"{j}|{st.inR}|{st.pending}|{par}|{fl}|" ++ ";".intercalate (vars.toList.map one)

partial def walk (c : Ctx) (st : St) (b : FnBody) : StateM W Unit := do
  let w ← get
  if w.steps > budget then
    set { w with overflow := true }
    return
  set { w with steps := w.steps + 1 }
  match b with
  | .vdecl x ty e rest =>
    let f? := callee? e
    let tags := match tagOf e with
      | some n => st.tags.insert x.idx n
      | none => st.tags
    let into (w : Std.HashMap Nat (List Nat)) (child parent : Nat) :=
      let l := w.getD child []
      if l.contains parent then w else w.insert child (parent :: l)
    let holders (ys : Array Arg) := (argVars ys).foldl (fun w a => into w (objOf st a) x.idx)
      st.within
    let (obj, within, fields) := match e with
      | .reset _ y => (st.obj.insert x.idx (objOf st y.idx), st.within, st.fields)
      | .proj i y =>
        let key := (objOf st y.idx, i)
        let o := st.fields.getD key x.idx
        (st.obj.insert x.idx o, into st.within o key.1, st.fields.insert key o)
      | .ctor _ ys | .reuse _ _ _ ys | .pap _ ys | .fap _ ys =>
        (st.obj.insert x.idx x.idx, holders ys, st.fields)
      | .ap y ys => (st.obj.insert x.idx x.idx, holders (ys.push (.var y)), st.fields)
      | _ => (st.obj.insert x.idx x.idx, st.within, st.fields)
    if !st.inR then
      let startHere := match c.row.start with
        | some (sc, _) => f? == some sc
        | none => false
      if startHere then
        modify fun w => { w with starts := w.starts + 1 }
        let st' : St := { st with inR := true, sup := {}, tags, obj, within, fields }
        if c.row.start.any (·.2) then
          walk c { st' with sup := st'.sup.insert x.idx (supOf c st' x ty e) } rest
        else walk c st' rest
      else walk c { st with tags, obj, within, fields } rest
    else
      let stopHere := match f? with
        | some f => c.row.stops.contains f
        | none => false
      if stopHere then
        let f := f?.getD ""
        modify fun w => { w with stopsHit := w.stopsHit.insert f }
        let allowed := (c.row.allow.lookup f).getD []
        release c st s!"stop {shortS f}" (some allowed) b x.idx
      else
        let s := supOf c st x ty e
        let s := if c.row.single then s.erase (x.idx, false) else s
        let pending := match f? with
          | some f =>
            if st.pending.isNone && c.row.caseAfter.contains f then some (f, x.idx) else st.pending
          | none => st.pending
        if pending != st.pending then
          modify fun w => { w with stopsHit := w.stopsHit.insert ((pending.map (·.1)).getD "") }
        walk c { st with sup := st.sup.insert x.idx s, tags, obj, within, fields, pending } rest
  | .jdecl _ _ _ rest => walk c st rest
  | .jmp j ys =>
    let some (xs, v) := c.jps[j.idx]? | modify fun w => { w with overflow := true }
    let mut st' := st
    for p in xs, y in ys do
      match y with
      | .var a =>
        st' := { st' with
          sup := st'.sup.insert p.x.idx (if scalarTy p.ty then {} else st.sup.getD a.idx {})
          tags := match st.tags[a.idx]? with
            | some n => st'.tags.insert p.x.idx n
            | none => st'.tags.erase p.x.idx
          obj := st'.obj.insert p.x.idx (objOf st a.idx) }
      | .erased =>
        st' := { st' with
          sup := st'.sup.insert p.x.idx {}
          tags := st'.tags.erase p.x.idx
          obj := st'.obj.insert p.x.idx p.x.idx }
    let fvj ← fvOf c (.jmp j #[])
    let keyVars := (fvj.toList ++ xs.toList.map (·.x.idx)).toArray.qsort (· < ·)
    let key := memoKey st' j.idx keyVars
    if (← get).memo.contains key then return
    modify fun w => { w with memo := w.memo.insert key }
    walk c st' v
  | .case _ x _ cs =>
    if let some (f, sv) := st.pending then
      if st.inR then
        let allowed := (c.row.allow.lookup f).getD []
        release c st s!"decision {shortS f}" (some allowed) b sv
        return
    for a in cs do
      match a with
      | .ctor info body => walk c { st with tags := st.tags.insert x.idx info.name } body
      | .default body => walk c st body
  | .set x _ y rest =>
    if !st.inR then walk c st rest
    else
      let sy : SupS := match y with
        | .var a => innerS (st.sup.getD a.idx {})
        | .erased => {}
      if !sy.isEmpty then
        let after ← fvOf c rest
        match aliasesOf st x.idx with
        | none =>
          modify fun w => { w with bad := bump w.bad s!"set x_{x.idx}: alias closure overflow" }
        | some aliases =>
          let shared := aliases.filter after.contains
          if !shared.isEmpty then
            modify fun w => { w with
              bad := bump w.bad s!"set x_{x.idx}: its object is also live as {shared}" }
      walk c { st with sup := st.sup.insert x.idx ((st.sup.getD x.idx {}).insertMany sy) } rest
  | .setTag x _ r => walk c { st with tags := st.tags.erase x.idx } r
  | .uset _ _ _ r | .sset _ _ _ _ _ r | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r =>
    walk c st r
  | .ret y =>
    if st.inR then
      let trap := match y with
        | .var a => st.tags[a.idx]? == some ``Except.error
        | .erased => false
      release c st (if trap then "ret trap" else "ret") none b 0
  | .unreachable => pure ()

/-- A plant = setup before the release point, an optional jp alias around it (formal `nv + 1` :=
`alias?`, `inJp` first), and a later use (`dec use`) after it; `v` = a dead R-bound allocation,
`w` = a live var without support, `nv…` = fresh ids. -/
structure Plant where
  setup : FnBody → FnBody := id
  alias? : Option Nat := none
  inJp : FnBody → FnBody := id
  use : Nat

def plantBox : CtorInfo := { name := `PlantBox.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }
def plantPayload : CtorInfo := { plantBox with name := `PlantPayload.mk }
def plantHolder : CtorInfo := { plantBox with name := `PlantHolder.mk }

/-- `single` rows bind only the start result, so their payload plants store `v` itself; the other
rows store a fresh payload, whose loss is the defect each payload plant targets. -/
def plantOf (kind : String) (v w nv : Nat) (single : Bool) : Option Plant :=
  let obj := FnBody.vdecl
  let payload (k : FnBody) : FnBody :=
    if single then k else obj ⟨nv + 1⟩ .object (.ctor plantPayload #[.var ⟨w⟩]) k
  let pv := if single then v else nv + 1
  match kind with
  | "dec" => some { use := v }
  | "ctor" => some { setup := obj ⟨nv⟩ .object (.ctor plantBox #[.var ⟨v⟩]), use := nv }
  | "pap" => some { setup := obj ⟨nv⟩ .object (.pap `PlantBox.f #[.var ⟨v⟩]), use := nv }
  | "jp" => some { alias? := some v, use := nv + 1 }
  | "set" => some { setup := .set ⟨w⟩ 0 (.var ⟨v⟩), use := w }
  | "aset" => some { alias? := some w, inJp := .set ⟨nv + 1⟩ 0 (.var ⟨v⟩), use := w }
  -- a payload stored into a container that consuming conversions (list → array → list) keep
  | "setarr" => some {
      setup := fun k => obj ⟨nv⟩ .object (.ctor plantBox #[.var ⟨w⟩])
        (payload (.set ⟨nv⟩ 0 (.var ⟨pv⟩)
          (obj ⟨nv + 4⟩ .object (.fap ``Array.mk #[.erased, .var ⟨nv⟩])
            (obj ⟨nv + 2⟩ .object (.fap ``Array.toList #[.erased, .var ⟨nv + 4⟩]) k))))
      use := nv + 2 }
  -- a store into an object that a live constructor holds
  | "contain" => some {
      setup := fun k => obj ⟨nv⟩ .object (.ctor plantBox #[.var ⟨w⟩])
        (obj ⟨nv + 2⟩ .object (.ctor plantHolder #[.var ⟨nv⟩])
          (payload (.set ⟨nv⟩ 0 (.var ⟨pv⟩) k)))
      use := nv + 2 }
  -- a store through one projection while a sibling projection of the same field stays live
  | "sibling" => some {
      setup := fun k => obj ⟨nv⟩ .object (.ctor plantBox #[.var ⟨w⟩])
        (obj ⟨nv + 3⟩ .object (.proj 0 ⟨nv⟩)
          (obj ⟨nv + 2⟩ .object (.proj 0 ⟨nv⟩)
            (payload (.set ⟨nv + 3⟩ 0 (.var ⟨pv⟩) k))))
      use := nv + 2 }
  | _ => none

/-- `hole u` = the release instruction with the later use `u` placed after it. -/
def Plant.apply (pl : Plant) (nv : Nat) (hole : (FnBody → FnBody) → FnBody) : FnBody :=
  let core := hole (.dec ⟨pl.use⟩ 1 true false)
  pl.setup <| match pl.alias? with
    | some a => .jdecl ⟨nv⟩ #[{ x := ⟨nv + 1⟩, borrow := false, ty := .object }] (pl.inJp core)
        (.jmp ⟨nv⟩ #[.var ⟨a⟩])
    | none => core

def prefixAlts (u : FnBody → FnBody) : FnBody → FnBody
  | .case t x ty cs => .case t x ty (cs.map fun
      | .ctor i b => .ctor i (u b)
      | .default b => .default (u b))
  | b => u b

/-- Rebuild the first release point after vdecl `sv`: a stop = that vdecl itself; a decision = the
first `case` after it (its later use goes into every alternative). -/
partial def plantAt (pl : Plant) (nv sv : Nat) (decision found : Bool) : FnBody → FnBody
  | .vdecl x ty e rest =>
    if x.idx == sv && !decision then
      pl.apply nv fun u => .vdecl x ty e (u (plantAt pl nv sv decision true rest))
    else .vdecl x ty e (plantAt pl nv sv decision (found || x.idx == sv) rest)
  | .case t x ty cs =>
    if decision && found then pl.apply nv fun u => prefixAlts u (.case t x ty cs)
    else .case t x ty (cs.map fun
      | .ctor i b => .ctor i (plantAt pl nv sv decision found b)
      | .default b => .default (plantAt pl nv sv decision found b))
  | .jdecl j xs b rest =>
    .jdecl j xs (plantAt pl nv sv decision found b) (plantAt pl nv sv decision found rest)
  | .set x i y r => .set x i y (plantAt pl nv sv decision found r)
  | .setTag x i r => .setTag x i (plantAt pl nv sv decision found r)
  | .uset x i y r => .uset x i y (plantAt pl nv sv decision found r)
  | .sset x i o y t r => .sset x i o y t (plantAt pl nv sv decision found r)
  | .inc x n c p r => .inc x n c p (plantAt pl nv sv decision found r)
  | .dec x n c p r => .dec x n c p (plantAt pl nv sv decision found r)
  | .del x r => .del x (plantAt pl nv sv decision found r)
  | b => b

def maxIdx (defs : Std.HashMap Nat IR.Expr) (jps : JPs) : Nat :=
  let m := defs.toList.foldl (fun m (k, _) => max m k) 0
  jps.toList.foldl (fun m (k, (xs, _)) => xs.foldl (fun m p => max m p.x.idx) (max m k)) m

def run (env : Environment) (row : Row) (body : FnBody) : W :=
  let (jps, defs) := collect body ({}, {})
  let c : Ctx := { row, env, jps, defs }
  ((walk c { inR := row.start.isNone } body).run {}).2

/-- RC census (inc of non-persistent vars, dec, del, isShared) for the IR ↔ emitted-C pin; EmitC
emits no call for an `inc` flagged persistent. -/
partial def census : FnBody → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | .vdecl _ _ e b, (i, d, l, s) => census b (i, d, l, if e matches .isShared _ then s + 1 else s)
  | .jdecl _ _ v b, acc => census b (census v acc)
  | .inc _ _ _ p b, (i, d, l, s) => census b (if p then i else i + 1, d, l, s)
  | .dec _ _ _ _ b, (i, d, l, s) => census b (i, d + 1, l, s)
  | .del _ b, (i, d, l, s) => census b (i, d, l + 1, s)
  | .set _ _ _ b, acc | .setTag _ _ b, acc | .uset _ _ _ b, acc | .sset _ _ _ _ _ b, acc =>
    census b acc
  | .case _ _ _ cs, acc => cs.foldl (fun acc a => census (altBody a) acc) acc
  | .ret _, acc | .jmp .., acc | .unreachable, acc => acc

/-- Callees of an IR body: fap/pap targets (constants included). -/
partial def callees : FnBody → Array Name → Array Name
  | .vdecl _ _ e b, acc => callees b (match e with
    | .fap f _ | .pap f _ => acc.push f
    | _ => acc)
  | .jdecl _ _ v b, acc => callees b (callees v acc)
  | .set _ _ _ b, acc | .setTag _ _ b, acc | .uset _ _ _ b, acc | .sset _ _ _ _ _ b, acc
  | .inc _ _ _ _ b, acc | .dec _ _ _ _ b, acc | .del _ b, acc => callees b acc
  | .case _ _ _ cs, acc => cs.foldl (fun acc a => callees (altBody a) acc) acc
  | .ret _, acc | .jmp .., acc | .unreachable, acc => acc

/-- E1 closure over the COMPILED call graph (IR = after implemented_by/csimp replacement). -/
def closure (env : Environment) (roots : List Name) :
    Std.HashSet Name × Array Name × Array Name × Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut work := roots.toArray
  let mut externs : Array Name := #[]
  let mut missing : Array Name := #[]
  let mut unsafes : Array Name := #[]
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      if ci.isUnsafe then unsafes := unsafes.push n
    match IR.findEnvDecl env n with
    | some (.fdecl _ _ _ body _) => work := work ++ callees body #[]
    | some (.extern ..) => externs := externs.push n
    | none => missing := missing.push n
  return (seen, externs, missing, unsafes)

/-- E1 extern classes (effect contracts; core runtime + `Fvapi.Hash.sha256` = U3 HACL* glue):
scalar = pure value, no retained allocation beyond the result; alloc = fresh result (+ consumed
owned args); update = in place when exclusive (owned arg returned), else copy; read = borrowed read,
no allocation. -/
def externClasses : List (String × List String) := [
  ("scalar", ["Int.add", "Int.decEq", "Int.decLe", "Int.decLt", "Int.natAbs", "Int.neg",
    "Int.ofNat", "Int.sub", "Nat.add", "Nat.ble", "Nat.decEq", "Nat.decLe", "Nat.decLt",
    "Nat.div", "Nat.mod", "Nat.mul", "Nat.pow", "Nat.shiftRight", "Nat.sub", "Char.ofNatAux",
    "mixHash",
    "System.Platform.getNumBits", "String.hash", "String.compare", "String.decEq",
    "String.decidableLT", "String.utf8ByteSize", "String.Pos.Raw.atEnd", "String.Pos.Raw.get",
    "String.Pos.Raw.next", "String.Pos.next", "String.decodeChar",
    "String.Slice.Pattern.Internal.memcmpStr", "UInt32.decEq", "UInt32.decLe", "UInt32.decLt",
    "UInt32.lor", "UInt32.ofBitVec", "UInt32.shiftLeft", "UInt32.shiftRight", "UInt32.toNat",
    "UInt32.toUInt8", "UInt64.shiftRight", "UInt64.toUSize", "UInt64.xor", "UInt8.decEq",
    "UInt8.decLe", "UInt8.decLt", "UInt8.land", "UInt8.lor", "UInt8.ofNat", "UInt8.shiftRight",
    "UInt8.sub", "UInt8.toNat", "UInt8.toUInt32", "USize.add", "USize.decEq", "USize.decLt",
    "USize.land", "USize.ofNat", "USize.ofNatLT", "USize.sub"]),
  ("alloc", ["Array.mk", "Array.mkEmpty", "Array.emptyWithCapacity", "Array.replicate",
    "Array.toList", "ByteArray.data", "String.ofList", "String.toList", "String.ofByteArray",
    "String.toUTF8",
    "String.Pos.Raw.extract", "ByteArray.emptyWithCapacity", "USize.repr", "Fvapi.Hash.sha256"]),
  ("update", ["Array.pop", "Array.propagateMark", "Array.push", "Array.set", "Array.set!",
    "Array.uset", "ByteArray.push", "String.append", "String.Internal.append", "String.push"]),
  ("read", ["Array.getInternal", "Array.getInternalBorrowed", "Array.get!Internal",
    "Array.get!InternalBorrowed", "Array.size", "Array.uget", "Array.ugetBorrowed", "Array.usize",
    "ByteArray.beq", "ByteArray.get", "ByteArray.size", "ByteArray.uget",
    "ByteArray.validateUTF8", "ptrAddrUnsafe"]),
  -- `lean_panic_fn`: prints the message, returns the default value; no cell, no retention
  ("panic", ["panicCore"])]

/-- Unsafe constants allowed in the closure: borrowed array reads + the address read behind
`withPtrEq` (read-only). -/
def unsafeAllow : List String :=
  ["Array.getInternalBorrowed", "Array.get!InternalBorrowed", "Array.ugetBorrowed", "ptrAddrUnsafe"]

/-- Shared mutable cells, effects and escapes from purity: forbidden in the closure. -/
def forbidden (s : String) : Bool :=
  ["IO.", "ST.", "EIO.", "BaseIO.", "EStateM.", "Thunk.", "Task.", "IO.Promise", "unsafeBaseIO",
   "unsafeIO", "unsafeEIO", "dbgTrace", "dbgSleep", "dbgStackTrace"].any
    (s.startsWith ·) || (s.splitOn ".Ref.").length > 1 || (s.splitOn "Prim.Ref").length > 1

def dev : Name := `Fvapi.Store.DevRuntime
def priv (n : Name) : Name := Name.mkNum (`_private ++ dev) 0 ++ dev ++ n
def P (n : String) : String := s!"_private.Fvapi.Store.DevRuntime.0.Fvapi.Store.DevRuntime.{n}"
def S (n : String) : String := s!"Fvapi.Store.{n}"

def respond : List String := [P "failure", P "invalid", P "success"]

def rows : List Row :=
  let mb := priv `modelBatch
  let checked := P "checked"
  let bEval := P "batchEvaluation"
  let fc := "Fvapi.Store.DevRuntime.forecast"
  let drive := "Fvapi.Store.DevRuntime.ModelOps.driveEvaluation"
  let pdec := S "decideBatchPrepared._redArg"
  let parser := P "commandParser"
  let qmap := s!"List.mapTR.loop._at_.{P "modelDrainPrefix"}.spec_0"
  let obs := S "CandidateData.observe._boxed"
  let token := "fap DevRuntime.checked"
  let resident :=
    "fap List.forIn'.loop._at_.Std.DHashMap.Internal.Raw₀.Const.insertManyIfNewUnit._at_." ++
    "Cost.sourcesHeld.spec_0.spec_0._redArg"
  let withRespond (stops : List String) (allow : List (String × List String))
      (respondAllow : List String) : List String × List (String × List String) :=
    (stops ++ respond, allow ++ respond.map (·, respondAllow))
  let sRow (id : String) (fn : Name) (stops : List String) (allow : List String) : Row :=
    let (stops, al) := withRespond stops (stops.map (·, allow)) [token]
    { id, fn, start := some (checked, true), stops, allow := al, single := true }
  let row (id : String) (fn : Name) (start : Option (String × Bool)) (stops : List String)
      (allow : List (String × List String)) (respondAllow : List String := []) : Row :=
    let (stops, al) := withRespond stops allow respondAllow
    { id, fn, start, stops, allow := al }
  [ sRow "S/modelBatch" mb [bEval] [token],
    sRow "S-W/modelBatch" mb [drive] [],
    row "M-A" mb (some (checked, false)) [bEval] [],
    row "M-P" mb (some (bEval, true)) [fc] [(fc, ["fap DevRuntime.batchEvaluation"])],
    row "M-F" mb (some (fc, true)) [drive] [],
    row "D-I" (priv `modelDrainPrefix) none [P "modelDrainPrefix", drive]
      [(P "modelDrainPrefix", ["fap Array.toList", "fap Nat.sub"]),
       (drive, ["fap DevRuntime.batchEvaluation", "fap List.mapTR.loop._at_.settleTickets.spec_0",
         "fap List.mapTR.loop._at_.DevRuntime.modelDrainPrefix.spec_0"])],
    sRow "S/drain" (priv `drain) [P "modelDrainPrefix", P "batch"] [token],
    sRow "S/closeStore" (priv `closeStore) [P "closeQueue"] [token],
    sRow "S/batch" (priv `batch) [pdec] [token],
    row "P-A/batch" (priv `batch) (some (checked, false)) [pdec]
      [(pdec, [resident, "ctor DevProtocol.Frame.mk", "pap prepareRecords._boxed",
        "fap DevConfig.Config.policy"])],
    { row "P-G/batch" (priv `batch) (some (obs, true)) [] [] with caseAfter := ["Nat.decLt"] },
    sRow "S/apply" (priv `apply) [parser] [token],
    row "P-A/apply" (priv `apply) (some (checked, false)) [parser]
      [(parser, [resident, "ctor DevProtocol.Frame.mk", "ctor List.cons"])],
    { row "P-G/apply" (priv `apply) (some (obs, true)) [] [] with caseAfter := ["Nat.decLt"] },
    sRow "S/enqueue" (priv `enqueue) [parser] [token],
    sRow "S-W/enqueue" (priv `enqueue) [S "enqueueTicket"] [],
    row "E-P" (priv `enqueue) (some (parser, true)) [qmap] [] ["fap DevRuntime.commandParser"],
    row "E-A" (priv `enqueue) (some (qmap, true)) [S "DevReply.reservation"]
      [(S "DevReply.reservation", ["fap DevBudget.admissionBytes", "fap Nat.add"])] ]

def fmtW (w : W) : String :=
  let f (m : Std.HashMap String Nat) := (m.toList.toArray.qsort (·.1 < ·.1)).toList.map
    fun (k, n) => s!"    {n}× {k}"
  "\n".intercalate (["  kinds:"] ++ f w.kinds ++ ["  roots:"] ++ f w.roots ++ ["  bad:"] ++ f w.bad)

def frameFns : List Name :=
  rows.foldl (fun acc r => if acc.contains r.fn then acc else acc ++ [r.fn]) []

def e1 (env : Environment) (planted : Bool) : IO UInt32 := do
  let roots := [`Fvapi.Store.DevRuntime.dispatch] ++ frameFns ++
    (if planted then [`Thunk.map, `IO.mkRef] else [])
  let (seen, externs, missing, unsafes) := closure env roots
  let classified := externClasses.foldl (fun acc (_, ns) => acc ++ ns) []
  let sorted (a : Array String) := a.qsort (· < ·)
  let unclassified := sorted ((externs.map toString).filter (!classified.contains ·))
  let badUnsafe := sorted ((unsafes.map toString).filter (!unsafeAllow.contains ·))
  let flagged := sorted ((seen.toArray.map toString).filter forbidden)
  IO.println (s!"E1 decls={seen.size} externs={externs.size} missing={missing.size} " ++
    s!"unsafe={unsafes.size} unclassified={unclassified.size} badUnsafe={badUnsafe.size} " ++
    s!"forbidden={flagged.size}")
  for n in sorted (missing.map toString) do IO.println s!"  MISSING {n}"
  for n in unclassified do IO.println s!"  UNCLASSIFIED {n}"
  for n in badUnsafe do IO.println s!"  UNSAFE {n}"
  for n in flagged.toList.take 20 do IO.println s!"  FORBIDDEN {n}"
  let ok := missing.isEmpty && unclassified.isEmpty && badUnsafe.isEmpty && flagged.isEmpty
  IO.println s!"E1 {if ok then "OK" else "FAIL"}"
  return if ok then 0 else 1

-- C8a-2 BEGIN
/-! C8a-2 compiled-IR coverage map, mode `--frames [--kinds] [--plant K]` (criterion
`.scratch/u4/w3/c8a2-criterion.md`; law `.claude/rules/cost-frame.md`). Per command-admission frame
function: every IR path = one declared template exit; every instruction sits in a step whose
supplier is named (C1 partition row | token span | own | HOLD span | atomic child | EMPTY | tail =
the frame's response); C1 rows replayed per path (a partition step = its row's region: same start,
same first release); frame decls reached only from declared sites; `--kinds` prints the map's
r kinds for `c8-frames.py` to compare with `C8Kinds.lean` (CostFrame's path lists). -/

namespace C8

instance : Inhabited Row := ⟨{ id := "", fn := .anonymous, start := none, stops := [] }⟩

inductive Mk where
  | entry
  | call (f : String)
  | after (f : String)
  | caseAfter (f : String)
  | ap (i : Nat)
  | afterAp (i : Nat)
  | ctor (c : String)
  deriving BEq, Inhabited

inductive Cls where
  | part (row : String)
  | token
  | own
  | hold
  | child
  | cell
  deriving BEq, Inhabited

structure Step where
  label : String
  marker : Mk
  cls : Cls
  kind : String
  needs : List String := []
  respond : List String := []
  error : Bool := false
  deriving Inhabited

structure Tpl where
  name : String
  steps : Array Step
  final : List String := []
  loop : Bool := false
  why : Option String := none
  deriving Inhabited

structure Frame where
  key : String
  fn : Name
  prelude : Bool := true
  ordered : List String
  tpls : Array Tpl
  deriving Inhabited

def fcN : String := "Fvapi.Store.DevRuntime.forecast"
def mo (n : String) : String := s!"Fvapi.Store.DevRuntime.ModelOps.{n}"
def driveE : String := mo "driveEvaluation"
def obsN : String := S "CandidateData.observe._boxed"
def qmapN : String := s!"List.mapTR.loop._at_.{P "modelDrainPrefix"}.spec_0"
def spec2N : String := s!"List.mapTR.loop._at_.{P "drain"}.spec_2"
def apN (i : Nat) : String := s!"<ap {i}>"
/-- `ModelOps.invalid` is private to `Fvapi.Store.DevModel`. -/
def mInv : String := "_private.Fvapi.Store.DevModel.0.Fvapi.Store.DevRuntime.ModelOps.invalid"

def stp (label : String) (marker : Mk) (cls : Cls) (kind : String) (needs : List String := [])
    (respond : List String := []) (error : Bool := false) : Step :=
  { label, marker, cls, kind, needs, respond, error }

def sTok (respond : List String := []) : Step :=
  stp "S" (.call (P "checked")) .token "16@1" (respond := respond)

def pureFrame (key : String) (fn : Name) (w1 : Step) (w1f : String) : Frame :=
  { key, fn, ordered := [P "checked", w1f, obsN]
    tpls := #[{ name := "full", steps := #[sTok,
      stp "P-A" (.after (P "checked")) (.part s!"P-A/{key}") "kept@2"
        (respond := [P "invalid", P "failure"]),
      w1,
      stp "P-G" (.call obsN) (.part s!"P-G/{key}") "released@4",
      stp "W2" (.caseAfter "Nat.decLt") .hold "event@5" (respond := [P "failure"])
        (error := true)] }] }

def frames : Array Frame :=
  let chk := P "checked"
  let inv := P "invalid"
  let fail := P "failure"
  let succ := P "success"
  let bEval := P "batchEvaluation"
  let parser := P "commandParser"
  let queue := stp "queue" (.call (P "closeQueue")) .child "event@2"
  let target := stp "target" (.after (P "closeQueue")) .own "own@3" (error := true)
  #[{ key := "modelBatch", fn := priv `modelBatch, ordered := [chk, bEval, fcN, driveE]
      tpls := #[{ name := "full", steps := #[sTok,
        stp "M-A" (.after chk) (.part "M-A") "released@2" (respond := [inv, fail]),
        stp "M-P" (.call bEval) (.part "M-P") "event@3",
        stp "M-F" (.call fcN) (.part "M-F") "released@4" (respond := [fail]) (error := true),
        stp "W" (.call driveE) .child "event@5"] }] },
    pureFrame "batch" (priv `batch)
      (stp "W1" (.call (S "decideBatchPrepared._redArg")) .child "event@3" (error := true))
      (S "decideBatchPrepared._redArg"),
    pureFrame "apply" (priv `apply) (stp "W1" (.call parser) .hold "event@3") parser,
    { key := "enqueue", fn := priv `enqueue
      ordered := [chk, parser, qmapN, S "DevReply.reservation", S "enqueueTicket"]
      tpls := #[
        { name := "full", final := [succ], steps := #[sTok [inv, fail],
          stp "E-P" (.call parser) (.part "E-P") "released@2",
          stp "E-A" (.call qmapN) (.part "E-A") "enqueueAnalysis@3",
          stp "reply" (.call (S "DevReply.reservation")) .own "own@5" (respond := [fail]),
          stp "ticket" (.ctor "Fvapi.Store.PendingTicket.mk") .own "own@6"
            (needs := [S "enqueueTicket"]) (respond := [fail])] },
        { name := "cancelled", steps := #[sTok [inv, fail],
          stp "E-P" (.call parser) (.part "E-P") "16@2" (respond := [succ, fail, inv])] }] },
    { key := "drain", fn := priv `drain
      ordered := [chk, S "drainPrefix", P "batch", spec2N, P "modelDrainPrefix"]
      tpls := #[
        { name := "pure", final := [succ], steps := #[sTok [inv],
          stp "D-P" (.call (S "drainPrefix")) .own "own@2" (respond := [succ]),
          stp "nested" (.call (P "batch")) .child "event@3",
          stp "settle" (.after (P "batch")) .own "own@5" (error := true)] },
        { name := "poisoned", final := [succ], steps := #[sTok [inv],
          stp "D-P" (.call (S "drainPrefix")) .own "own@2" (respond := [succ]),
          stp "unavailable" (.call spec2N) .own "own@4",
          stp "settle" (.after succ) .own "own@5" (error := true)] },
        { name := "model", steps := #[sTok [inv],
          stp "loop" (.call (S "drainPrefix")) .hold "event@6"
            (needs := [P "modelDrainPrefix"])] }] },
    { key := "modelDrainPrefix", fn := priv `modelDrainPrefix, prelude := false
      ordered := [driveE]
      tpls := #[
        { name := "misfit", loop := true, steps := #[
          stp "D-I" .entry (.part "D-I") "misfit" (error := true)] },
        { name := "fit", why := some "inside drain's loop HOLD (loop.event)", steps := #[
          stp "D-I" .entry (.part "D-I") "event" (error := true),
          stp "W_k" (.call driveE) .child "event"] }] },
    { key := "closeQueue", fn := priv `closeQueue, prelude := false, ordered := [P "drain"]
      tpls := #[
        { name := "iterate", loop := true, why := some "unrolled as closeQueue/0..2", steps := #[
          stp "iter" .entry .hold "event@k" (needs := [P "drain"]) (error := true)] },
        { name := "settle", why := some "unrolled as closeQueue/0..2", steps := #[
          stp "iter" .entry .hold "event@k" (needs := [P "drain"]) (error := true),
          stp "final" (.after (P "drain")) .cell "own16" (error := true)] },
        { name := "empty", why := some "unrolled as closeQueue/0..2", steps := #[
          stp "final" (.ctor "Except.ok") .cell "own16"] }] },
    { key := "closeStore", fn := priv `closeStore
      ordered := [chk, P "closeQueue", mo "pendingResponse", S "ModelWriter.closing", mo "drive"]
      tpls := #[
        { name := "model", steps := #[sTok [inv, fail], queue, target,
          stp "W_close" (.call (S "ModelWriter.closing")) .hold "event@4"
            (needs := [mo "drive"])] },
        { name := "nomodel", steps := #[sTok [inv, fail], queue, target] },
        { name := "pending", steps := #[sTok [inv, fail], queue,
          stp "pending" (.call (mo "pendingResponse")) .own "own@5"] }] },
    { key := "continueOperation", fn := `Fvapi.Store.DevRuntime.ModelOps.continueOperation
      ordered := [mo "resume", apN 3, S "DevRender.ok"]
      tpls := #[{ name := "full", steps := #[
        stp "setup" .entry .own "own@1" (respond := [mInv]),
        stp "W'" (.call (mo "resume")) .child "event@2" (error := true),
        stp "finish" (.ap 3) .child "event@3",
        stp "nested" (.afterAp 3) .own "own@4" (error := true),
        stp "reply" (.call (S "DevRender.ok")) .own "own@5"] }] },
    { key := "finish", fn := priv `dispatchOperation._lam_0, prelude := false
      ordered := [P "closeStore"]
      tpls := #[
        { name := "close", why := some "finish HOLD twin scope", steps := #[
          stp "guards" .entry .hold "guards",
          stp "close" (.call (P "closeStore")) .child "event"] },
        { name := "cell", why := some "finish HOLD twin scope", steps := #[
          stp "guards" .entry .hold "guards",
          stp "cell" (.ctor "Except.ok") .cell "own16"] }] }]

/-- Command arms of `dispatchOperation` (+ `dispatch` → `dispatchOperation`). -/
def frameArms : List String :=
  [P "modelBatch", P "batch", P "apply", P "enqueue", P "drain", P "closeStore",
    mo "continueOperation", P "dispatchOperation"]

/-- E-A40's other bounds (criterion § Prelude; consultant-54 Q7 pass). -/
def excludedArms : List String :=
  [P "readOperation", P "ticketOperation", P "stage", P "importFixture",
    S "DevRuntime.exportFixture", mo "pausedExport", P "observe",
    S "DevRuntime.diagnosticPage", P "diagnosticRelease", S "counter",
    P "configure", P "initStore", P "openStore", P "clock", mo "installCut", mo "installFaults",
    mo "crashOperation"]

def respondAll : List String := respond ++ [mInv]

/-- Declared (caller, callee) sites of frame decls over E1's closure (criterion § Closed world). -/
def sites : List (String × String) :=
  let lam := P "dispatchOperation._lam_0"
  [("Fvapi.Store.DevRuntime.dispatch", P "dispatchOperation"),
    (P "dispatchOperation", P "modelBatch"), (P "dispatchOperation", P "batch"),
    (P "dispatchOperation", P "apply"), (P "dispatchOperation", P "enqueue"),
    (P "dispatchOperation", P "drain"), (P "dispatchOperation", P "closeStore"),
    (P "dispatchOperation", mo "continueOperation"),
    (P "dispatchOperation", P "dispatchOperation._closed_0"),
    (P "drain", P "batch"), (P "drain", P "modelDrainPrefix"),
    (P "modelDrainPrefix", P "modelDrainPrefix"), (P "closeQueue", P "drain"),
    (P "closeQueue", P "closeQueue"), (P "closeStore", P "closeQueue"), (lam, P "closeStore"),
    (lam ++ "._boxed", lam), (P "dispatchOperation._closed_0", lam ++ "._boxed")]

def tracked : List String :=
  (sites.map (·.2)).eraseDups

/-! ## Walk -/

inductive Work where
  | none
  | noAlloc
  | scalar
  | proj
  | wrap
  | alloc
  deriving BEq

/-- Candidate: template `t`; `k` steps opened (0 = EMPTY); `hist` = (step, opening site). -/
structure Cand where
  t : Nat
  k : Nat
  req : List String := []
  armed : Option Nat := none
  err : Bool := false
  tail : Option String := none
  loopVar : Option Nat := none
  hist : List (Nat × String) := []
  closeAt : Option String := none
  /-- wrapper cells in the open `cell` step (at most one: its kind is a 16 B cell) -/
  wraps : Nat := 0
  deriving BEq, Inhabited

def Cand.key (c : Cand) : String :=
  s!"{c.t}.{c.k}.{c.req}.{c.armed}.{c.err}.{c.tail}.{c.loopVar}.{c.hist}.{c.closeAt}.{c.wraps}"

structure RowSt where
  inR : Bool
  done : Bool := false
  pending : Option (String × Nat) := none
  deriving BEq, Inhabited

def RowSt.key (r : RowSt) : String := s!"{r.inR}{r.done}{r.pending}"

structure PS where
  cands : Array Cand
  rows : Array RowSt
  prov : Std.HashMap Nat String := {}
  /-- ctor known from a case arm, a ctor/reuse binding or a jmp actual: prunes the other arms
  (the reuse pattern `isShared` → two cases on one flag) -/
  tags : Std.HashMap Nat Name := {}
  alias : Std.HashMap Nat Nat := {}
  jstack : List Nat := []

structure Acc where
  steps : Nat := 0
  memo : Std.HashSet String := {}
  fails : Array String := #[]
  causes : Std.HashSet String := {}
  exits : Std.HashMap String Nat := {}
  extents : Std.HashSet String := {}
  reached : Std.HashMap String (Std.HashSet String) := {}
  rets : Nat := 0
  fvc : Std.HashMap Nat VSet := {}
  stop : Bool := false

structure FCtx where
  env : Environment
  fr : Frame
  fnS : String
  params : Array Param
  jps : JPs
  defs : Std.HashMap Nat IR.Expr
  rws : Array Row
  budget : Nat

def isConst (env : Environment) (f : Name) : Bool :=
  match IR.findEnvDecl env f with
  | some (.fdecl _ xs _ _ _) => xs.isEmpty
  | _ => false

def smallArg (c : FCtx) : Arg → Bool
  | .var v => match c.defs[v.idx]? with
    | some (.lit (.num n)) => n < 2 ^ 32
    | some (.fap f _) => f.toString == "List.lengthTR._redArg"
    | _ => false
  | .erased => false

/-- noAlloc trust (criterion § IR classifier): each a runtime fact, site-checked. -/
def noAllocCall (c : FCtx) (f : String) (ys : Array Arg) (ty : IRType) : Bool :=
  if ["Nat.decEq", "Nat.decLt", "Nat.decLe", "String.decEq", "List.isEmpty._redArg"].contains f
  then ty == .uint8
  else if f == "List.lengthTR._redArg" then true
  else if f == "Nat.add" || f == "Nat.sub" then ys.size == 2 && ys.all (smallArg c)
  else false

def scalarRes (ty : IRType) : Bool :=
  ty.isScalar || ty == .tagged || ty == .erased || ty == .void

def wrapCtor (n : Name) : Bool := n == ``Except.ok || n == ``Except.error

/-- EmitC: a Nat literal < 2^32 = `lean_unsigned_to_nat` (boxed); larger = `lean_cstr_to_nat`. -/
def classify (c : FCtx) (ty : IRType) (e : IR.Expr) : Work :=
  match e with
  | .ctor i _ => if !i.isRef then .none else if wrapCtor i.name then .wrap else .alloc
  | .reuse _ i _ _ => if wrapCtor i.name then .wrap else .alloc
  | .reset .. | .proj .. | .uproj .. | .sproj .. | .unbox .. | .isShared .. => .none
  | .lit (.num n) => if ty.isScalar || n < 2 ^ 32 then .none else .alloc
  | .lit (.str _) => .alloc
  | .box .. | .pap .. | .ap .. => .alloc
  | .fap f ys =>
    if ys.isEmpty && isConst c.env f then .none
    else if noAllocCall c f.toString ys ty then .noAlloc
    else if projLike.contains f then .proj
    else if scalarRes ty then .scalar
    else .alloc

def permits (cls : Option Cls) (err : Bool) (w : Work) : Bool :=
  match w with
  | .none | .noAlloc => true
  | _ => match cls with
    | some (.part _) | some .own | some .hold => true
    | some .token => w == .scalar || w == .proj || (err && w == .wrap)
    | some .cell => w == .wrap
    | some .child | none => err && w == .wrap

def unsupportedTy : IRType → Bool
  | .struct .. | .union .. => true
  | _ => false

def rootOf (ps : PS) (v : Nat) : Nat := ps.alias.getD v v

def paramIdx (c : FCtx) (ps : PS) (v : Nat) : Option Nat :=
  c.params.findIdx? (·.x.idx == rootOf ps v)

/-- The marker-relevant name of a vdecl: callee (fap/pap), `<ap i>` of parameter i (1-based). -/
def nameOf (c : FCtx) (ps : PS) : IR.Expr → Option String
  | .fap f _ | .pap f _ => some f.toString
  | .ap y _ => (paramIdx c ps y.idx).map fun i => apN (i + 1)
  | _ => none

def ctorOf : IR.Expr → Option String
  | .ctor i _ | .reuse _ i _ _ => some i.name.toString
  | _ => none

def opens (mk : Mk) (n? : Option String) (ctor? : Option String) : Bool :=
  match mk with
  | .call f => n? == some f
  | .ap i => n? == some (apN i)
  | .ctor k => ctor? == some k
  | _ => false

def opensAfter (mk : Mk) (n? : Option String) : Bool :=
  match mk with
  | .after f => n? == some f
  | .afterAp i => n? == some (apN i)
  | _ => false

def site (x : Nat) : String := s!"x_{x}"

/-- C1 replay at a vdecl (`C1Roots.walk` :321–350): events (row, kind). -/
def c1Call (rws : Array Row) (st : Array RowSt) (f? : Option String) (x : Nat) :
    Array RowSt × Array (Nat × String) := Id.run do
  let mut st := st
  let mut evs : Array (Nat × String) := #[]
  for i in [0:rws.size] do
    let r := rws[i]!
    let s := st[i]!
    if s.done then continue
    let some f := f? | continue
    if !s.inR then
      if let some (sc, _) := r.start then
        if f == sc then
          st := st.set! i { s with inR := true }
          evs := evs.push (i, "start")
    else if r.stops.contains f then
      st := st.set! i { s with inR := false, done := true }
      evs := evs.push (i, s!"stop {f}")
    else if s.pending.isNone && r.caseAfter.contains f then
      st := st.set! i { s with pending := some (f, x) }
      evs := evs.push (i, s!"arm {f}")
  return (st, evs)

/-- C1 replay at a `case`: a pending `caseAfter` releases (decision). -/
def c1Case (st : Array RowSt) : Array RowSt × Array (Nat × String) := Id.run do
  let mut st := st
  let mut evs : Array (Nat × String) := #[]
  for i in [0:st.size] do
    let s := st[i]!
    if s.inR && !s.done then
      if let some (f, _) := s.pending then
        st := st.set! i { s with inR := false, done := true }
        evs := evs.push (i, s!"decision {f}")
  return (st, evs)

def partIdx (tpl : Tpl) (row : String) : Option Nat :=
  tpl.steps.findIdx? fun s => s.cls == .part row

/-- Alignment of one candidate's transitions at one instruction with the C1 replay's events. -/
def aligned (c : FCtx) (tpl : Tpl) (opened closed : List Nat) (marked : Bool)
    (evs : Array (Nat × String)) : Bool := Id.run do
  for (i, ev) in evs do
    let r := c.rws[i]!
    if ev.startsWith "arm" then continue
    let starting := ev == "start"
    match partIdx tpl r.id with
    | some s =>
      if starting && !opened.contains s then return false
      if !starting && !closed.contains s then return false
    | none => if !starting && r.single && !marked then return false
  for s in opened do
    if let .part row := tpl.steps[s]!.cls then
      if (tpl.steps[s]!.marker != .entry) &&
          !evs.any fun (i, ev) => ev == "start" && c.rws[i]!.id == row then return false
  for s in closed do
    if let .part row := tpl.steps[s]!.cls then
      if !evs.any fun (i, ev) => !ev.startsWith "arm" && ev != "start" && c.rws[i]!.id == row
      then return false
  return true

abbrev Out := Except String (Array Cand)

/-- Open step `k` (0-based) of `tpl` at `here`. -/
def openStep (cd : Cand) (tpl : Tpl) (here : String) : Cand :=
  { cd with k := cd.k + 1, req := tpl.steps[cd.k]!.needs, armed := none, err := false, wraps := 0
            hist := cd.hist ++ [(cd.k, here)] }

/-- One candidate across one vdecl `x := e`. -/
def stepVdecl (c : FCtx) (ps : PS) (cd : Cand) (x : Nat) (e : IR.Expr) (w : Work)
    (evs : Array (Nat × String)) : Out := do
  let tpl := c.fr.tpls[cd.t]!
  let n? := nameOf c ps e
  let ordered := n?.any (c.fr.ordered.contains ·)
  if cd.loopVar.isSome then throw "loop"
  if let some _ := cd.tail then
    if ordered || n? == some c.fnS then throw "order"
    if w == .none || w == .noAlloc || w == .wrap then return #[cd] else throw "unassigned"
  -- a self-call = the loop rule alone; a `fap` only (`walkF` keeps it iff `ret` of it follows)
  if n? == some c.fnS then
    let isFap := match e with
      | .fap .. => true
      | _ => false
    if isFap && tpl.loop && cd.k == tpl.steps.size && cd.req.isEmpty then
      let cd' := { cd with loopVar := some x, closeAt := some s!"self {site x}" }
      if aligned c tpl [] [cd.k - 1] true evs then return #[cd'] else throw "boundary"
    else throw "loop"
  let mut cd := cd
  let mut opened : List Nat := []
  let mut closed : List Nat := []
  let mut marked := false
  let mut used := false
  let curCls (cd : Cand) : Option Cls := if cd.k == 0 then none else some tpl.steps[cd.k - 1]!.cls
  -- `call f` | `ap i` | `ctor C` opening the next step (the instruction belongs to it)
  if let some s := tpl.steps[cd.k]? then
    if opens s.marker n? (ctorOf e) then
      if !cd.req.isEmpty then throw "order"
      if cd.k > 0 then closed := closed ++ [cd.k - 1]
      opened := opened ++ [cd.k]
      cd := openStep cd tpl (site x)
      marked := true
      used := true
  -- a required inner marker
  if !used then
    if let some f := n? then
      if cd.req.contains f then
        cd := { cd with req := cd.req.erase f }
        marked := true
        used := true
  -- a declared respond exit (the call = the response; a wrapper-only tail follows)
  let mut respondLbl : Option String := none
  if !used && cd.k > 0 then
    let s := tpl.steps[cd.k - 1]!
    if let some g := n? then
      if s.respond.contains g then respondLbl := some s!"respond {shortS g}@{s.label}"
      else if cd.k == tpl.steps.size && cd.req.isEmpty && tpl.final.contains g then
        respondLbl := some s!"full+{shortS g}"
  let cd0 := cd
  let closed0 := closed
  -- the instruction's work, in the step it belongs to
  let workOk := used || permits (curCls cd) cd.err w
  if !workOk && respondLbl.isNone then
    if ordered then throw "order" else throw "unassigned"
  if curCls cd == some .cell && w == .wrap then
    cd := { cd with wraps := cd.wraps + 1 }
    if cd.wraps > 1 then throw "unassigned"
  -- `after f` opening the next step after this instruction
  let mut afterUsed := false
  if let some s := tpl.steps[cd.k]? then
    if opensAfter s.marker n? then
      if !cd.req.isEmpty then throw "order"
      if cd.k > 0 then closed := closed ++ [cd.k - 1]
      opened := opened ++ [cd.k]
      cd := openStep cd tpl s!"after {site x}"
      marked := true
      afterUsed := true
  -- `caseAfter g` arming at the first g call
  let mut armedNow := false
  if let some s := tpl.steps[cd.k]? then
    if let .caseAfter g := s.marker then
      if cd.armed.isNone && n? == some g then
        cd := { cd with armed := some x }
        armedNow := true
  if ordered && !used && !afterUsed && !armedNow then throw "order"
  let mut out : Array Cand := #[]
  if let some lbl := respondLbl then
    if aligned c tpl opened (closed0 ++ [cd0.k - 1]) true evs then
      out := out.push { cd0 with tail := some lbl, closeAt := some (site x) }
  if workOk && aligned c tpl opened closed marked evs then out := out.push cd
  if out.isEmpty then throw "boundary"
  return out

/-- One candidate across one `case x` (caseAfter opening at the armed call's decision). -/
def stepCase (c : FCtx) (ps : PS) (cd : Cand) (x : Nat) (evs : Array (Nat × String)) : Out := do
  let tpl := c.fr.tpls[cd.t]!
  if cd.tail.isSome || cd.loopVar.isSome then return #[cd]
  let mut cd := cd
  let mut opened : List Nat := []
  let mut closed : List Nat := []
  if let some v := cd.armed then
    if rootOf ps x != rootOf ps v then throw "boundary"
    if !cd.req.isEmpty then throw "order"
    if cd.k > 0 then closed := closed ++ [cd.k - 1]
    opened := opened ++ [cd.k]
    cd := openStep cd tpl s!"case {site x}"
  if aligned c tpl opened closed (!opened.isEmpty) evs then return #[cd] else throw "boundary"

def dedupC (cs : Array Cand) : Array Cand :=
  cs.foldl (fun acc c => if acc.contains c then acc else acc.push c) #[]

def provOf (c : FCtx) (ps : PS) (e : IR.Expr) : String :=
  match e with
  | .fap f ys =>
    if ys.isEmpty && isConst c.env f then "const"
    else if f.toString == c.fnS then "self" else "call"
  | .pap .. | .ap .. => "call"
  | .proj _ y => if ps.prov[y.idx]? == some "err" then "err" else "other"
  | .ctor i ys | .reuse _ i _ ys =>
    if i.name == ``Except.error &&
      ys.any (fun | .var v => ps.prov[v.idx]? == some "err" | .erased => false) then "err"
    else "other"
  | _ => "other"

def noteFail (c : FCtx) (causes : List String) (where_ : String) : StateM Acc Unit := do
  let causes := causes.eraseDups
  modify fun a => { a with
    causes := causes.foldl (·.insert ·) a.causes
    fails := if a.fails.size < 40 then a.fails.push s!"FAIL {causes} {c.fr.key} at {where_}"
      else a.fails }

def recordExit (c : FCtx) (cd : Cand) (lbl : String) (closeAt : String) : StateM Acc Unit := do
  let tpl := c.fr.tpls[cd.t]!
  let key := s!"{c.fr.key}/{tpl.name} {lbl}"
  modify fun a => { a with exits := a.exits.insert key (a.exits.getD key 0 + 1) }
  let opens := cd.hist.toArray
  for j in [0:opens.size] do
    let (s, o) := opens[j]!
    let cl := if j + 1 < opens.size then opens[j + 1]!.2 else closeAt
    modify fun a => { a with
      extents := a.extents.insert s!"{c.fr.key}/{tpl.name}/{tpl.steps[s]!.label} {o} -> {cl}" }

def retCand (c : FCtx) (ps : PS) (cd : Cand) (y : Arg) : Except String String := do
  let tpl := c.fr.tpls[cd.t]!
  let cur := if cd.k == 0 then "EMPTY" else tpl.steps[cd.k - 1]!.label
  let v? := match y with | .var v => some v.idx | .erased => none
  let some v := v? | throw "provenance"
  if let some lv := cd.loopVar then
    if rootOf ps v == rootOf ps lv then return s!"loop@{cur}" else throw "loop"
  if let some lbl := cd.tail then return lbl
  match ps.prov[rootOf ps v]? <|> ps.prov[v]? with
  | some "const" => return s!"trap@{cur}"
  | some "err" =>
    if cd.k > 0 && tpl.steps[cd.k - 1]!.error then return s!"error@{cur}"
    else throw "undeclared"
  | _ =>
    if !tpl.loop && cd.k == tpl.steps.size && cd.req.isEmpty then return "full"
    else throw "undeclared"

def memoKeyF (ps : PS) (j : Nat) (vars : List Nat) : String :=
  let cs := (ps.cands.map Cand.key).qsort (· < ·)
  let rs := ps.rows.map RowSt.key
  -- `retCand` + `case` read prov at rootOf v: the root's prov + tags join the key
  let pv := (vars.toArray.qsort (· < ·)).map fun v =>
    let r := rootOf ps v
    s!"{v}:{ps.prov[v]?}:{r}:{ps.tags[v]?}:{ps.prov[r]?}:{ps.tags[r]?}"
  s!"{j}|{cs}|{rs}|{pv}|{ps.jstack}"

partial def walkF (c : FCtx) (ps : PS) (b : FnBody) : StateM Acc Unit := do
  let a ← get
  if a.stop then return
  if a.steps > c.budget then
    noteFail c ["overflow"] "budget"
    modify fun a => { a with stop := true }
    return
  set { a with steps := a.steps + 1 }
  match b with
  | .vdecl x ty e rest =>
    if unsupportedTy ty then
      noteFail c ["unsupported"] (site x.idx)
      return
    let n? := nameOf c ps e
    let (rows', evs) := c1Call c.rws ps.rows (match e with
      | .fap f _ | .pap f _ => some f.toString
      | _ => none) x.idx
    for (i, ev) in evs do
      if ev.startsWith "stop " || ev.startsWith "arm " then
        let r := c.rws[i]!.id
        let nm := (ev.splitOn " ").getD 1 ""
        modify fun a => { a with
          reached := a.reached.insert r ((a.reached.getD r {}).insert nm) }
    let w := classify c ty e
    -- EmitC's tail call (LCNF/EmitC.lean:527–531): the self `fap`'s continuation = `ret` of its
    -- var; anything between (inc/dec/del, a jmp) = a real call holding the frame across it
    let tailRet := match rest with
      | .ret (.var y) => y.idx == x.idx
      | _ => false
    let mut next : Array Cand := #[]
    let mut drops : List String := []
    for cd in ps.cands do
      match stepVdecl c ps cd x.idx e w evs with
      | .ok cs =>
        for cd' in cs do
          if cd'.loopVar == some x.idx && !tailRet then drops := drops ++ ["loop"]
          else next := next.push cd'
      | .error cause => drops := drops ++ [cause]
    if next.isEmpty then
      noteFail c drops s!"{site x.idx} {n?.getD ""}"
      return
    let tags := match e with
      | .ctor i _ | .reuse _ i _ _ => ps.tags.insert x.idx i.name
      | _ => ps.tags
    walkF c { ps with cands := dedupC next, rows := rows', tags
                      prov := ps.prov.insert x.idx (provOf c ps e) } rest
  | .jdecl _ _ _ rest => walkF c ps rest
  | .set x _ y rest =>
    let p := match y with
      | .var v => if ps.prov[v.idx]? == some "err" then some "err" else none
      | .erased => none
    let ps := match p with
      | some s => { ps with prov := ps.prov.insert x.idx s }
      | none => ps
    walkF c ps rest
  | .setTag x _ r => walkF c { ps with tags := ps.tags.erase x.idx } r
  | .uset _ _ _ r | .sset _ _ _ _ _ r | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => walkF c ps r
  | .case _ x _ alts =>
    let (rows', evs) := c1Case ps.rows
    let mut next : Array Cand := #[]
    let mut drops : List String := []
    for cd in ps.cands do
      match stepCase c ps cd x.idx evs with
      | .ok cs => next := next ++ cs
      | .error cause => drops := drops ++ [cause]
    if next.isEmpty then
      noteFail c drops s!"case {site x.idx}"
      return
    let isCall := ps.prov[rootOf ps x.idx]? == some "call" ||
      ps.prov[rootOf ps x.idx]? == some "self" || ps.prov[x.idx]? == some "call"
    let known := ps.tags[x.idx]?
    let listed := alts.toList.filterMap fun | .ctor i _ => some i.name | .default _ => none
    for alt in alts do
      match alt with
      | .ctor i body =>
        if known.any (· != i.name) then continue
        let ps' := { ps with rows := rows', tags := ps.tags.insert x.idx i.name }
        if isCall && i.name == ``Except.error then
          walkF c { ps' with cands := dedupC (next.map ({ · with err := true }))
                             prov := ps.prov.insert x.idx "err" } body
        else walkF c { ps' with cands := dedupC next } body
      | .default body =>
        if known.any (listed.contains ·) then continue
        walkF c { ps with cands := dedupC next, rows := rows' } body
  | .ret y =>
    modify fun a => { a with rets := a.rets + 1 }
    let mut ok : Array (Cand × String) := #[]
    let mut drops : List String := []
    for cd in ps.cands do
      match retCand c ps cd y with
      | .ok lbl => ok := ok.push (cd, lbl)
      | .error cause => drops := drops ++ [cause]
    if ok.isEmpty then
      let v := match y with | .var v => s!"x_{v.idx} {ps.prov[v.idx]?}" | .erased => "◾"
      let cs := ps.cands.toList.map fun cd => (cd.t, cd.k, cd.tail, cd.req)
      noteFail c drops s!"ret {v} cands {cs}"
      return
    let fulls := (ok.filter fun (_, l) => l.startsWith "full").map (·.1.t)
    if (fulls.toList.eraseDups).length > 1 then
      noteFail c ["ambiguous"] s!"ret templates {fulls}"
      return
    for (cd, lbl) in ok do recordExit c cd lbl (cd.closeAt.getD "ret")
  | .jmp j ys =>
    let some (xs, v) := c.jps[j.idx]?
      | noteFail c ["missing"] s!"jmp {j.idx}"
        return
    if ps.jstack.contains j.idx then
      noteFail c ["cycle"] s!"jmp {j.idx}"
      return
    let mut ps := { ps with jstack := j.idx :: ps.jstack }
    for p in xs, y in ys do
      match y with
      | .var a =>
        ps := { ps with prov := ps.prov.insert p.x.idx (ps.prov.getD a.idx "other")
                        alias := ps.alias.insert p.x.idx (rootOf ps a.idx)
                        tags := match ps.tags[a.idx]? with
                          | some n => ps.tags.insert p.x.idx n
                          | none => ps.tags.erase p.x.idx }
      | .erased =>
        ps := { ps with prov := ps.prov.insert p.x.idx "other", tags := ps.tags.erase p.x.idx }
    let acc ← get
    let (fv, fvc) := (fvM c.jps v).run acc.fvc
    set { acc with fvc }
    let vars := fv.toList ++ xs.toList.map (·.x.idx) ++
      (ps.cands.toList.filterMap (·.armed)) ++ (ps.cands.toList.filterMap (·.loopVar))
    let key := memoKeyF ps j.idx vars
    if (← get).memo.contains key then return
    modify fun a => { a with memo := a.memo.insert key }
    walkF c ps v
  | .unreachable => pure ()

/-- jmp targets in a body (a nested jdecl's own body = its own node). -/
partial def jmpsOf : FnBody → List Nat
  | .vdecl _ _ _ b | .jdecl _ _ _ b | .set _ _ _ b | .setTag _ _ b | .uset _ _ _ b
  | .sset _ _ _ _ _ b | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => jmpsOf b
  | .case _ _ _ cs => cs.toList.flatMap fun a => jmpsOf (altBody a)
  | .jmp j _ => [j.idx]
  | _ => []

/-- A jp reachable from its own body (IR jps are non-recursive; C1's `fvM` would not terminate). -/
def jpCycle (jps : JPs) : Bool := Id.run do
  for (j, (_, v)) in jps.toList do
    let mut seen : Std.HashSet Nat := {}
    let mut work := jmpsOf v
    while !work.isEmpty do
      let k := work.head!
      work := work.tail!
      if k == j then return true
      if seen.contains k || seen.size > 100000 then continue
      seen := seen.insert k
      work := (match jps[k]? with | some (_, b) => jmpsOf b | none => []) ++ work
  return false

def frameRun (env : Environment) (fr : Frame) (xs : Array Param) (body : FnBody)
    (budget : Nat) : Acc :=
  let (jps, defs) := collect body ({}, {})
  let rws := (rows.filter (·.fn == fr.fn)).toArray
  let c : FCtx := { env, fr, fnS := fr.fn.toString, params := xs, jps, defs, rws, budget }
  let cands := (Array.range fr.tpls.size).map fun t =>
    let tpl := fr.tpls[t]!
    let cd : Cand := { t, k := 0 }
    if tpl.steps[0]?.any (·.marker == .entry) then openStep cd tpl "entry" else cd
  let ps : PS := { cands, rows := rws.map fun r => { inR := r.start.isNone } }
  if jpCycle jps then ((noteFail c ["cycle"] "jp graph").run {}).2
  else ((walkF c ps body).run {}).2

/-! ## Static checks -/

/-- A step's kind in a closeQueue template (`closeQueue/n` = n − 1 iterate passes + settle). -/
def cqKind (fr : Frame) (tpl label : String) : Option String :=
  ((fr.tpls.find? (·.name == tpl)).bind fun t => t.steps.find? (·.label == label)).map (·.kind)

/-- The class a kind head sits on: a C1-backed r (released, kept, enqueueAnalysis, misfit; 16 also
on the S token) needs its partition row; event = HOLD | child | a partition claiming no release;
own = own; own16 = a cell; guards = HOLD. -/
def kindFits (cls : Cls) (kind : String) : Bool :=
  let head := (kind.splitOn "@").headD ""
  match cls with
  | .part _ => ["released", "kept", "16", "enqueueAnalysis", "misfit", "event"].contains head
  | .token => head == "16"
  | .own => head == "own"
  | .cell => head == "own16"
  | .hold => head == "event" || head == "guards"
  | .child => head == "event"

def labelRoots (cls : Cls) (kind : String) : Option (List String) :=
  let head := (kind.splitOn "@").headD ""
  if head == "released" then some []
  else if head == "16" then
    if cls == .token then some ["fap DevRuntime.checked"]
    else some ["fap DevRuntime.commandParser"]
  else if head == "enqueueAnalysis" then some ["fap DevBudget.admissionBytes", "fap Nat.add"]
  else if head == "misfit" then some ["fap Array.toList", "fap Nat.sub"]
  else none

def markName : Mk → Option String
  | .call f | .after f | .caseAfter f => some f
  | _ => none

/-- Static map checks (stage 1): row refs, boundaries vs C1 starts/stops, labels → `exit r`. -/
def staticChecks (frs : Array Frame) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  for fr in frs do
    if fr.tpls.isEmpty then out := out.push ("undeclared", s!"{fr.key}: no template")
    let rws := rows.filter (·.fn == fr.fn)
    for tpl in fr.tpls do
      for i in [0:tpl.steps.size] do
        let s := tpl.steps[i]!
        let closing : List String :=
          (match tpl.steps[i + 1]? with
            | some nx => (markName nx.marker).toList
            | none => if tpl.loop then [fr.fn.toString] else []) ++ s.respond
        if !kindFits s.cls s.kind then
          out := out.push ("costframe",
            s!"{fr.key}/{tpl.name}/{s.label}: kind {s.kind} off its class")
        if s.cls == .token then
          for r in rws.filter (·.single) do
            for (stop, al) in r.allow do
              if !al.all (["fap DevRuntime.checked"].contains ·) then
                out := out.push ("exit r", s!"{fr.key}/{tpl.name}/S {r.id} at {shortS stop}")
        if let .part row := s.cls then
          match rws.find? (·.id == row) with
          | none => out := out.push ("boundary", s!"{fr.key}/{tpl.name}/{s.label}: no row {row}")
          | some r =>
            let okStart := match s.marker, r.start with
              | .entry, none => true
              | .call f, some (g, true) => f == g
              | .after f, some (g, false) => f == g
              | _, _ => false
            if !okStart then
              out := out.push ("boundary", s!"{fr.key}/{tpl.name}/{s.label}: start ≠ {r.id}")
            for g in closing do
              if !(r.stops.contains g || r.caseAfter.contains g) then
                out := out.push ("boundary",
                  s!"{fr.key}/{tpl.name}/{s.label}: closes at {shortS g} ∉ {r.id} stops")
            if let some roots := labelRoots s.cls s.kind then
              for g in closing do
                let al := (r.allow.lookup g).getD []
                if !al.all (roots.contains ·) then
                  out := out.push ("exit r",
                    s!"{fr.key}/{tpl.name}/{s.label} {s.kind} at {shortS g}: {al}")
  -- CostFrame's closeQueue = one pass kind for every n: the unrolled passes must agree
  for fr in frs.filter (·.key == "closeQueue") do
    let iterK := cqKind fr "iterate" "iter"
    let setI := cqKind fr "settle" "iter"
    let setF := cqKind fr "settle" "final"
    let empF := cqKind fr "empty" "final"
    if iterK != setI || setF != empF then
      out := out.push ("costframe",
        s!"closeQueue passes: iterate {iterK}, settle {setI} {setF}, empty {empF}")
  return out

/-! ## Prelude, closed world, finish -/

/-- Prelude walk (`dispatch`, `dispatchOperation`): the first frame | excluded call per path. -/
partial def walkPre (env : Environment) (arms : List String) (jps : JPs)
    (st : Option String × Std.HashMap Nat String × Option Nat) (b : FnBody) :
    StateM (Std.HashMap String Nat × Array String × Nat) Unit := do
  let (arm, prov, expect) := st
  let bump (k : String) : StateM (Std.HashMap String Nat × Array String × Nat) Unit :=
    modify fun (m, f, n) => (m.insert k (m.getD k 0 + 1), f, n)
  let bad (k : String) : StateM (Std.HashMap String Nat × Array String × Nat) Unit :=
    modify fun (m, f, n) => (m, if f.size < 20 then f.push k else f, n)
  let (_, _, n) ← get
  if n > 3000000 then
    bad "overflow"
    return
  modify fun (m, f, n) => (m, f, n + 1)
  match b with
  | .vdecl x _ e rest =>
    if expect.isSome then
      bad s!"unmapped: work after frame call {arm} at x_{x.idx}"
      return
    let f? := callee? e
    if let some f := f? then
      if arms.contains f then
        if arm.isNone then
          walkPre env arms jps (some f, prov, some x.idx) rest
        else bad s!"unmapped: frame call {shortS f} after {arm}"
        return
      -- an excluded arm's caller continuation is walked too: a frame call there = unmapped
      if arm.isNone && excludedArms.contains f then
        walkPre env arms jps (some s!"excluded {f}", prov, none) rest
        return
    let p := match e with
      | .fap f ys => if ys.isEmpty && isConst env f then "const"
          else if respondAll.contains f.toString then "respond" else s!"call {shortS f.toString}"
      | .ctor i ys =>
        let has (k : String) := ys.any fun
          | .var v => prov[v.idx]? == some k
          | .erased => false
        if wrapCtor i.name && has "respond" then "respond"
        else if i.name == ``Except.error then (if has "err" then "err" else "trap") else "other"
      | .proj _ y => if prov[y.idx]? == some "err" then "err" else "other"
      | _ => "other"
    walkPre env arms jps (arm, prov.insert x.idx p, expect) rest
  | .set x _ y r =>
    let p := match y with
      | .var v => prov[v.idx]?
      | .erased => none
    if p == some "respond" || p == some "err" then
      walkPre env arms jps (arm, prov.insert x.idx (p.getD ""), expect) r
    else walkPre env arms jps st r
  | .jdecl _ _ _ r | .setTag _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r
  | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => walkPre env arms jps st r
  | .case _ x _ alts =>
    for a in alts do
      match a with
      | .ctor i body =>
        if i.name == ``Except.error && (prov.getD x.idx "").startsWith "call" then
          walkPre env arms jps (arm, prov.insert x.idx "err", expect) body
        else walkPre env arms jps st body
      | .default body => walkPre env arms jps st body
  | .ret y =>
    let v := match y with | .var v => v.idx | .erased => 0
    match arm, expect with
    | some f, some ev =>
      if v == ev then bump s!"frame {shortS f}"
      else bad s!"unmapped: ret ≠ frame result {shortS f}"
    | some a, none => bump s!"excluded {shortS ((a.splitOn " ").getD 1 "")}"
    | _, _ => match prov[v]? with
      | some "const" => bump "trap"
      | some "trap" => bump "trap cell"
      | some "err" => bump "error"
      | some "respond" => bump "respond"
      | p => bad s!"unmapped: ret {p} at x_{v}"
  | .jmp j ys =>
    let some (xs, v) := jps[j.idx]?
      | bad s!"missing jp {j.idx}"
        return
    let mut prov := prov
    let mut expect := expect
    for p in xs, y in ys do
      if let .var a := y then
        prov := prov.insert p.x.idx (prov.getD a.idx "other")
        if expect == some a.idx then expect := some p.x.idx
    walkPre env arms jps (arm, prov, expect) v
  | .unreachable => pure ()

def bodyOf (env : Environment) (n : Name) : Option (Array Param × FnBody) :=
  match IR.findEnvDecl env n with
  | some (.fdecl _ xs _ b _) => some (xs, b)
  | _ => none

/-- A straight-line body (vdecls + inc/dec) ending in `ret`: its vdecls in order + the ret arg. -/
partial def straight : FnBody → Option (List (Nat × IR.Expr) × Arg)
  | .vdecl x _ e b => (straight b).map fun (ds, r) => ((x.idx, e) :: ds, r)
  | .inc _ _ _ _ b | .dec _ _ _ _ b => straight b
  | .ret y => some ([], y)
  | _ => none

/-- Resolve continueOperation's 3rd argument at its sole site to (target, captured, ap args). -/
def finishCheck (getB : Name → Option (Array Param × FnBody)) :
    Array String × Array String := Id.run do
  let mut out : Array String := #[]
  let mut bad : Array String := #[]
  let some (_, dop) := getB (priv `dispatchOperation) | return (out, #["missing dispatchOperation"])
  let (_, ddefs) := collect dop ({}, {})
  let callSites := ddefs.toList.filter fun (_, e) => callee? e == some (mo "continueOperation")
  if callSites.length != 1 then bad := bad.push s!"unmapped: continue sites {callSites.length}"
  for (_, e) in callSites do
    let arg := match e with
      | .fap _ ys => ys[2]?
      | _ => none
    let some (.var av) := arg
      | bad := bad.push "unmapped: continue arg"
        continue
    match ddefs[av.idx]? with
    | some (.fap g #[]) =>
      out := out.push s!"FINISH arg = {shortS g.toString}"
      let some (_, gb) := getB g
        | bad := bad.push s!"missing {g}"
          continue
      -- the initializer returns its one pap; captures = closed-constant reads alone
      let shape := (straight gb).bind fun (ds, r) => match ds.reverse, r with
        | (px, .pap t caps) :: reads, .var rv =>
          let consts := reads.filterMap fun (v, e) => match e with
            | .fap k #[] => if (getB k).any (·.1.isEmpty) then some v else none
            | _ => none
          if rv.idx == px && consts.length == reads.length &&
              caps.all (fun | .var v => consts.contains v.idx | .erased => false)
          then some (t, caps.size) else none
        | _, _ => none
      match shape with
      | some (t, caps) =>
        let tS := t.toString
        let inner := if tS.endsWith "._boxed" then
            (match getB t with
             | some (_, tb) =>
               let (_, tdefs) := collect tb ({}, {})
               (tdefs.toList.filterMap fun (_, e) => match e with
                 | .fap f _ => if f.toString ++ "._boxed" == tS then some f else none
                 | _ => none).head?
             | none => none)
          else some t
        let some lam := inner
          | bad := bad.push s!"unmapped: target {tS}"
            continue
        if tS.endsWith "._boxed" then
          -- a forwarding shim: unbox/box around one `lam` call whose result (or its box) returns
          let fwd := (getB t).any fun (txs, tb) => (straight tb).any fun (ds, r) =>
            let hits := ds.filter fun (_, e) => match e with
              | .fap f ys => f == lam && ys.size == txs.size
              | _ => false
            let extra := ds.filter fun (_, e) => match e with
              | .unbox .. | .box .. => false
              | .fap f _ => f != lam
              | _ => true
            match hits, r with
            | [(cx, _)], .var rv => extra.isEmpty && (rv.idx == cx || ds.any fun (v, e) =>
                v == rv.idx && (match e with
                  | .box _ y => y.idx == cx
                  | _ => false))
            | _, _ => false
          if !fwd then bad := bad.push s!"unmapped: {shortS tS} does more than forward"
        let some (lxs, _) := getB lam
          | bad := bad.push s!"missing {lam}"
            continue
        let some (_, cb) := getB `Fvapi.Store.DevRuntime.ModelOps.continueOperation
          | bad := bad.push "missing continueOperation"
            continue
        let (_, cdefs) := collect cb ({}, {})
        let apArgs := cdefs.toList.filterMap fun (_, e) => match e with
          | .ap _ ys => some ys.size
          | _ => none
        out := out.push
          s!"FINISH target = {shortS lam.toString} caps={caps} ap={apArgs} params={lxs.size}"
        if lam != priv `dispatchOperation._lam_0 then
          bad := bad.push s!"unmapped: finish target {lam}"
        if apArgs != [2] || caps + 2 != lxs.size then
          bad := bad.push s!"unmapped: finish arity caps={caps} ap={apArgs} params={lxs.size}"
      | none => bad := bad.push s!"unmapped: closed body shape {shortS g.toString}"
    | _ => bad := bad.push "unmapped: continue arg is not a closed constant"
  return (out, bad)

/-- Every fap/pap of a tracked frame decl over E1's closure sits at a declared site. -/
def siteCheck (env : Environment) (getB : Name → Option (Array Param × FnBody)) :
    Array String × Array String := Id.run do
  let roots := [`Fvapi.Store.DevRuntime.dispatch] ++ frameFns ++
    [priv `dispatchOperation._lam_0]
  let (seen, _, _, _) := closure env roots
  let mut counts : Std.HashMap String Nat := {}
  for n in seen.toList do
    let some (_, b) := getB n | continue
    for f in callees b #[] do
      if tracked.contains f.toString then
        let k := s!"{n} -> {f}"
        counts := counts.insert k (counts.getD k 0 + 1)
  let mut out : Array String := #[]
  let mut bad : Array String := #[]
  for (k, m) in counts.toList.toArray.qsort (·.1 < ·.1) do
    out := out.push s!"SITE {shortS k} {m}"
    let parts := k.splitOn " -> "
    if !sites.contains (parts.getD 0 "", parts.getD 1 "") then
      bad := bad.push s!"unmapped: site {shortS k}"
  return (out, bad)

/-! ## Plants (criterion § Plants) -/

partial def rewriteFirst (p : IR.Expr → Bool) (g : VarId → IRType → IR.Expr → FnBody → FnBody) :
    FnBody → FnBody × Bool
  | .vdecl x ty e b =>
    if p e then (g x ty e b, true) else
      let (b', d) := rewriteFirst p g b
      (.vdecl x ty e b', d)
  | .jdecl j xs v b =>
    let (v', d) := rewriteFirst p g v
    if d then (.jdecl j xs v' b, true) else
      let (b', d) := rewriteFirst p g b
      (.jdecl j xs v b', d)
  | .set x i y b => let (b', d) := rewriteFirst p g b; (.set x i y b', d)
  | .setTag x i b => let (b', d) := rewriteFirst p g b; (.setTag x i b', d)
  | .uset x i y b => let (b', d) := rewriteFirst p g b; (.uset x i y b', d)
  | .sset x i o y t b => let (b', d) := rewriteFirst p g b; (.sset x i o y t b', d)
  | .inc x n c q b => let (b', d) := rewriteFirst p g b; (.inc x n c q b', d)
  | .dec x n c q b => let (b', d) := rewriteFirst p g b; (.dec x n c q b', d)
  | .del x b => let (b', d) := rewriteFirst p g b; (.del x b', d)
  | .case tid x ty cs => Id.run do
    let mut done := false
    let mut cs' : Array Alt := #[]
    for a in cs do
      if done then cs' := cs'.push a
      else match a with
        | .ctor i b =>
          let (b', d) := rewriteFirst p g b
          cs' := cs'.push (.ctor i b')
          done := d
        | .default b =>
          let (b', d) := rewriteFirst p g b
          cs' := cs'.push (.default b')
          done := d
    return (.case tid x ty cs', done)
  | b => (b, false)

def calls (f : String) (e : IR.Expr) : Bool := callee? e == some f

partial def retTo (y : Arg) : FnBody → FnBody
  | .vdecl x ty e b => .vdecl x ty e (retTo y b)
  | .inc x n c q b => .inc x n c q (retTo y b)
  | .dec x n c q b => .dec x n c q (retTo y b)
  | .ret _ => .ret y
  | b => b

def renameCall (to : Name) : VarId → IRType → IR.Expr → FnBody → FnBody
  | x, ty, .fap _ ys, b => .vdecl x ty (.fap to ys) b
  | x, ty, e, b => .vdecl x ty e b

def irPlant (k : String) (n : Name) (xs : Array Param) (b : FnBody) : FnBody :=
  let (jps, defs) := collect b ({}, {})
  let nv := maxIdx defs jps + 10
  let p0 : Arg := .var (xs[0]?.map (·.x) |>.getD ⟨0⟩)
  let p1 : Arg := .var (xs[1]?.map (·.x) |>.getD ⟨0⟩)
  let after (f : String) (ins : VarId → FnBody → FnBody) : FnBody :=
    (rewriteFirst (calls f) (fun x ty e r => .vdecl x ty e (ins x r)) b).1
  let ns := n.toString
  match k with
  | "unassigned" => if ns == P "batch" then .vdecl ⟨nv⟩ .object (.ctor plantBox #[p0]) b else b
  | "freshleaf" => if ns == P "enqueue" then after (S "QueueState.contains") (fun _ r =>
      .vdecl ⟨nv⟩ .tobject (.fap `Nat.add #[p0, p1]) r) else b
  | "control" => if ns == P "enqueue" then after (S "QueueState.contains") (fun _ r =>
      .vdecl ⟨nv⟩ .uint8 (.fap `Nat.decLt #[p0, p1]) r) else b
  | "childwork" => if ns == mo "continueOperation" then after (mo "resume") (fun x r =>
      .vdecl ⟨nv⟩ .object (.ctor plantBox #[.var x]) r) else b
  | "reorder" => if ns == P "modelBatch" then
      let b1 := (rewriteFirst (calls fcN) (renameCall (priv `batchEvaluation)) b).1
      (rewriteFirst (calls (P "batchEvaluation")) (renameCall fcN.toName) b1).1 else b
  | "extra" => if ns == P "modelBatch" then after driveE (fun x r =>
      .vdecl ⟨nv⟩ .object (.fap fcN.toName #[.var x]) r) else b
  | "crossed" => if ns == P "modelBatch" then after (P "batchEvaluation") (fun x r =>
      .vdecl ⟨nv⟩ .object (.fap (priv `failure) #[.var x]) r) else b
  | "loop" => if ns == P "closeQueue" then
      (rewriteFirst (fun | .ctor i _ => i.name == ``Except.ok | _ => false)
        (fun x ty e r => .vdecl ⟨nv⟩ .object (.fap n #[p0, p1]) (.vdecl x ty e r)) b).1 else b
  | "arity" => if ns == P "dispatchOperation._closed_0" then
      (rewriteFirst (fun | .pap .. => true | _ => false) (fun x ty e r => match e with
        | .pap t caps => .vdecl x ty (.pap t (caps.push (caps[0]?.getD .erased))) r
        | _ => .vdecl x ty e r) b).1 else b
  | "target2" => if ns == P "dispatchOperation._closed_0" then
      (rewriteFirst (fun | .pap .. => true | _ => false) (fun x ty e r => match e with
        | .pap _ caps => .vdecl x ty (.pap (priv `closeStore) caps) r
        | _ => .vdecl x ty e r) b).1 else b
  -- the initializer returns a wrapper over its pap (request-time work outside every walk)
  | "wrapfinish" => if ns == P "dispatchOperation._closed_0" then
      (rewriteFirst (fun | .pap .. => true | _ => false) (fun x ty e _ =>
        .vdecl x ty e (.vdecl ⟨nv⟩ .object (.fap `C8.plantWrap #[.var x]) (.ret (.var ⟨nv⟩))))
        b).1 else b
  | "shimret" => if ns == P "dispatchOperation._lam_0._boxed" then retTo p1 b else b
  -- a self-call with RC work between it and its `ret` = no EmitC tail call
  | "nontail" => if ns == P "closeQueue" then
      (rewriteFirst (calls ns) (fun x ty e r => match e with
        | .fap _ #[_, .var s] => .inc s 1 true false (.vdecl x ty e (.dec s 1 true false r))
        | _ => .vdecl x ty e r) b).1 else b
  -- a self `pap` before `ret` of it = a closure, never a tail call
  | "selfpap" => if ns == P "closeQueue" then
      (rewriteFirst (calls ns) (fun x ty e r => match e with
        | .fap f ys => .vdecl x ty (.pap f ys) r
        | _ => .vdecl x ty e r) b).1 else b
  -- Nat.sub of a small literal and a parameter: one small operand earns no noAlloc trust
  | "subleaf" => if ns == P "enqueue" then after (S "QueueState.contains") (fun _ r =>
      .vdecl ⟨nv⟩ .tobject (.lit (.num 1)) (.vdecl ⟨nv + 1⟩ .tobject
        (.fap `Nat.sub #[.var ⟨nv⟩, p1]) r)) else b
  | "missing" => if ns == P "batch" then .jmp ⟨999999⟩ #[] else b
  -- EmitC: a Nat literal ≥ 2^32 = `lean_cstr_to_nat` (GMP parse); below = boxed, no allocation
  | "biglit" => if ns == P "batch" then .vdecl ⟨nv⟩ .tobject (.lit (.num (2 ^ 32))) b else b
  | "smalllit" => if ns == P "batch" then .vdecl ⟨nv⟩ .tobject (.lit (.num (2 ^ 32 - 1))) b else b
  | "tailwork" => if ns == P "modelBatch" then after (P "invalid") (fun x r =>
      .vdecl ⟨nv⟩ .object (.ctor plantBox #[.var x]) r) else b
  | "cycle" => if ns == P "batch" then .jdecl ⟨nv⟩ #[] (.jmp ⟨nv⟩ #[]) (.jmp ⟨nv⟩ #[]) else b
  | "unsupported" => if ns == P "batch" then .vdecl ⟨nv⟩ (.struct none #[]) (.lit (.num 0)) b else b
  | "provenance" => if ns == P "batch" then .ret .erased else b
  | "twocells" => if ns == P "closeQueue" then
      (rewriteFirst (fun | .ctor i _ => i.name == ``Except.ok | _ => false)
        (fun x ty e r => .vdecl x ty e (.vdecl ⟨nv⟩ .object (.ctor
          { name := ``Except.ok, cidx := 1, size := 1, usize := 0, ssize := 0 } #[.var x]) r)) b).1
    else b
  | _ => b

/-- Plant `memo` (G3): a jp body reads only alias x_2 of x_1; the arms of `case x_1` differ in
x_1's provenance alone once the shared step-b marker resets `err` (error arm: error@b; ok arm:
undeclared). -/
def memoFrame : Frame :=
  { key := "memofix", fn := `C8.memoFix, prelude := false, ordered := []
    tpls := #[{ name := "t", why := some "memo fixture", steps := #[
      stp "a" (.call "C8.f") .own "own@1",
      stp "b" (.call "C8.g") .own "own@2" (error := true),
      stp "c" (.call "C8.h") .own "own@3"] }] }

def memoBody : FnBody :=
  let v (i : Nat) : VarId := ⟨i⟩
  let alt (n : Name) (cidx : Nat) : Alt :=
    .ctor { name := n, cidx, size := 1, usize := 0, ssize := 0 } (.jmp ⟨902⟩ #[])
  .vdecl (v 1) .object (.fap `C8.f #[])
    (.jdecl ⟨901⟩ #[{ x := v 2, borrow := false, ty := .object }]
      (.jdecl ⟨902⟩ #[]
        (.vdecl (v 5) .object (.fap `C8.g #[])
          (.jdecl ⟨903⟩ #[] (.ret (.var (v 2))) (.jmp ⟨903⟩ #[])))
        (.case `Except (v 1) .object #[alt ``Except.error 0, alt ``Except.ok 1]))
      (.jmp ⟨901⟩ #[.var (v 1)]))

def editStep (label : String) (f : Step → Step) (t : Tpl) : Tpl :=
  { t with steps := t.steps.map fun s => if s.label == label then f s else s }

def editTpl (tpl label : String) (f : Step → Step) (fr : Frame) : Frame :=
  { fr with tpls := fr.tpls.map fun t => if t.name == tpl then editStep label f t else t }

def mapPlant (k : String) (frs : Array Frame) : Array Frame :=
  let edit (key tpl label : String) (f : Step → Step) : Array Frame :=
    frs.map fun fr => if fr.key == key then editTpl tpl label f fr else fr
  match k with
  | "moved" => edit "modelBatch" "full" "M-P" ({ · with marker := .after (P "batchEvaluation") })
  | "omitted" => edit "modelBatch" "full" "M-F" ({ · with error := false })
  | "exitr" => edit "enqueue" "cancelled" "E-P" ({ · with kind := "released@2" })
  | "kind" => edit "modelBatch" "full" "M-F" ({ · with kind := "kept@4" })
  -- a class-valid kind (head own16): only the settle-derived kinds can see it
  | "settlekind" => edit "closeQueue" "settle" "final" ({ · with kind := "own16@9" })
  | "mfhold" => edit "modelBatch" "full" "M-F" ({ · with cls := .hold })
  | "memo" => frs.push memoFrame
  | "ambiguous" => frs.map fun fr =>
      if fr.key == "modelBatch" then { fr with tpls := fr.tpls ++ fr.tpls } else fr
  | _ => frs

/-! ## Kinds -/

def kindsLines (frs : Array Frame) : Array String := Id.run do
  let mut out : Array String := #[]
  for fr in frs do
    for tpl in fr.tpls do
      match tpl.why with
      | some why => out := out.push s!"NOKINDS {fr.key}/{tpl.name} {why}"
      | none =>
        let ks := (if fr.prelude then ["own@0"] else []) ++ tpl.steps.toList.map (·.kind)
        out := out.push s!"KINDS {fr.key}/{tpl.name} {" ".intercalate ks}"
    if fr.key == "closeQueue" then
      -- /0 = empty's cell; /n = n − 1 iterate passes + the settle pass (drain + final cell)
      let unroll (i : Nat) (k : Option String) := (k.getD "?").replace "@k" s!"@{i}"
      for n in [0, 1, 2] do
        let ks := if n == 0 then [(cqKind fr "empty" "final").getD "?"] else
          (List.range (n - 1)).map (fun i => unroll (i + 1) (cqKind fr "iterate" "iter")) ++
            [unroll n (cqKind fr "settle" "iter"), (cqKind fr "settle" "final").getD "?"]
        out := out.push s!"KINDS closeQueue/{n} {" ".intercalate ks}"
  return out

/-! ## Mode -/

def run8 (env : Environment) (args : List String) : IO UInt32 := do
  let plant := ((args.dropWhile (· != "--plant")).drop 1).head?.getD ""
  let budget := if plant == "overflow" then 10 else 3000000
  let frs := mapPlant plant frames
  let getB (n : Name) : Option (Array Param × FnBody) :=
    if plant == "memo" && n == memoFrame.fn then some (#[], memoBody)
    else (bodyOf env n).map fun (xs, b) => (xs, irPlant plant n xs b)
  let mut causes : Std.HashSet String := {}
  let mut fails : Array String := #[]
  -- stage 1: static map
  for (cause, d) in staticChecks frs do
    causes := causes.insert cause
    fails := fails.push s!"FAIL [{cause}] static {d}"
  -- stage 2: closed world + finish
  let (sOut, sBad) := siteCheck env getB
  for l in sOut do IO.println l
  let (fOut, fBad) := finishCheck getB
  for l in fOut do IO.println l
  for d in sBad ++ fBad do
    causes := causes.insert ((d.splitOn ":").headD d)
    fails := fails.push s!"FAIL [{(d.splitOn ":").headD d}] {d}"
  -- stage 3: frames + prelude
  for fr in frs do
    let some (xs, body) := getB fr.fn
      | causes := causes.insert "missing"
        fails := fails.push s!"FAIL [missing] {fr.fn}"
        continue
    let a := frameRun env fr xs body budget
    IO.println s!"FRAME {fr.key} steps={a.steps} rets={a.rets} fails={a.fails.size}"
    for (k, m) in a.exits.toList.toArray.qsort (·.1 < ·.1) do IO.println s!"EXIT {k} {m}"
    for e in a.extents.toList.toArray.qsort (· < ·) do IO.println s!"EXTENT {e}"
    -- the replay is complete only when every path of the frame was walked
    for r in rows.filter (·.fn == fr.fn) do
      if !a.fails.isEmpty then continue
      -- plant `replay`: one reached stop dropped after a clean walk (the compare alone fires)
      let mine := (sortStr (a.reached.getD r.id {})).drop
        (if plant == "replay" && r.id == "M-P" then 1 else 0)
      let c1 := sortStr (run env r body).stopsHit
      IO.println s!"REPLAY {r.id} {mine.map shortS}"
      if mine != c1 then
        causes := causes.insert "boundary"
        fails := fails.push
          s!"FAIL [boundary] replay {r.id}: {mine.map shortS} ≠ C1 {c1.map shortS}"
    causes := a.causes.fold (·.insert ·) causes
    fails := fails ++ a.fails
  let arms := if plant == "unmapped" then frameArms.erase (P "closeStore") else frameArms
  for fn in [`Fvapi.Store.DevRuntime.dispatch, priv `dispatchOperation] do
    let some (_, body) := getB fn
      | causes := causes.insert "missing"
        continue
    let (jps, _) := collect body ({}, {})
    let ((), (m, bad, _)) := (walkPre env arms jps (none, {}, none) body).run ({}, #[], 0)
    for (k, n) in m.toList.toArray.qsort (·.1 < ·.1) do
      IO.println s!"PRELUDE {shortS fn.toString} {k} {n}"
    for d in bad do
      causes := causes.insert ((d.splitOn ":").headD d)
      fails := fails.push s!"FAIL [{(d.splitOn ":").headD d}] prelude {d}"
  if args.contains "--kinds" then
    for l in kindsLines frs do IO.println l
  for f in fails do IO.println f
  let cs := sortStr causes
  IO.println s!"FRAMES {if cs.isEmpty then "OK" else "FAIL"} fails={fails.size} causes={cs}"
  return if cs.isEmpty then 0 else 1

end C8
-- C8a-2 END

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Fvapi.Store.DevRuntime }] {} (trustLevel := 0)
  if args.head? == some "--dump" then
    for a in args.tail do
      let n := if a.startsWith "p:" then priv (a.drop 2).toString.toName else a.toName
      match IR.findEnvDecl env n with
      | some d => IO.println s!"=== {n}\n{format d}"
      | none => IO.println s!"=== {n} MISSING"
    return 0
  if args.head? == some "--census" then
    for fn in frameFns do
      match IR.findEnvDecl env fn with
      | some (.fdecl _ _ _ body _) =>
        let (i, d, l, s) := census body (0, 0, 0, 0)
        IO.println s!"IRCOUNT {fn} inc={i} dec={d} del={l} shared={s}"
      | _ => IO.println s!"IRCOUNT {fn} MISSING"
    return 0
  if args.head? == some "--closure" then return ← e1 env (args.contains "--plant")
  -- C8a-2 main BEGIN
  if args.head? == some "--frames" then return ← C8.run8 env args.tail
  -- C8a-2 main END
  let only := args.filter (!·.startsWith "--")
  let mut rc : UInt32 := 0
  for row in rows do
    if !only.isEmpty && !only.contains row.id then continue
    let some (.fdecl _ _ _ body _) := IR.findEnvDecl env row.fn
      | IO.println s!"{row.id} MISSING-DECL {row.fn}"
        rc := 1
        continue
    let w := run env row body
    let missing := (row.stops ++ row.caseAfter).filter fun s =>
      !w.stopsHit.contains s && !respond.contains s
    let status := if w.overflow then "OVERFLOW" else if row.start.isSome && w.starts == 0 then
      "MISSING-START" else if !missing.isEmpty then s!"MISSING-STOP {missing.map shortS}"
      else if w.bad.isEmpty then "OK" else "BAD"
    if status != "OK" then rc := 1
    IO.println s!"{row.id} {status} steps={w.steps} starts={w.starts}\n{fmtW w}"
    if status == "OK" then
      let (jps, defs) := collect body ({}, {})
      let nv := maxIdx defs jps + 10
      match w.firstExit with
      | none => IO.println s!"  plants: NO-SITE (every R-bound allocation is a declared root)"
      | some ex =>
        let v := ex.rbound[0]!
        for kind in ["dec", "ctor", "pap", "jp", "set", "aset", "setarr", "sibling", "contain"] do
          if kind != "dec" && kind != "ctor" && kind != "pap" && kind != "jp" &&
              ex.liveOuter.isEmpty then
            IO.println s!"  plant {kind}: NO-OUTER"
            rc := 1
            continue
          let wv := ex.liveOuter[0]?.getD 0
          -- the plant's own scaffolding is declared, so only the mechanism under test can fire
          let extra := match kind with
            | "setarr" => ["fap Array.mk", "fap Array.toList", "ctor PlantBox.mk"]
            | "sibling" => ["ctor PlantBox.mk"]
            | "contain" => ["ctor PlantBox.mk", "ctor PlantHolder.mk"]
            | _ => []
          let prow := { row with allow := (row.stops ++ row.caseAfter).map fun s =>
            (s, ((row.allow.lookup s).getD []) ++ extra) }
          let some pl := plantOf kind v wv nv row.single | continue
          let pw := run env prow (plantAt pl nv ex.stopVar ex.decision false body)
          let fired := !pw.bad.isEmpty
          let verdict := if fired then "FIRES" else "SILENT"
          IO.println s!"  plant {kind} (v=x_{v}, w=x_{wv}, at x_{ex.stopVar}): {verdict}"
          if !fired then rc := 1
      if w.roots.toList.any (·.1.startsWith "stop") then
        let ew := run env { row with allow := row.allow.map fun (s, _) => (s, []) } body
        let fired := !ew.bad.isEmpty
        IO.println s!"  plant expect: {if fired then "FIRES" else "SILENT"}"
        if !fired then rc := 1
      else IO.println "  plant expect: N/A (no declared root at a stop)"
  return rc
