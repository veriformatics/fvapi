import Fvapi.Store.GraphBy
import FvapiRef.Store.GraphBy

/-! Store walks SW-A6 red check (`docs/contracts/U4A-storewalk.md` `| SW-A6 |`): the construction
checker's NEW-root meaning on a synthetic serial step, counted. Per family F: a prestate with X OLD
items of F, then one NEW item appended by `extend` (the step's one authority event roots it); the
World binds the NEW root's ref to its exact payload (`pos`: the newest-first scan meets the NEW item
first) or to a wrong payload of the right kind (`bad`: the NEW witness fails ⇒ the frozen scan
walks every OLD item = the false tail); early exits `none` (no record at the root's ref) + `kind`
(the root addressed at a wrong-kind ref; not the descriptor arm, which checks the ref itself); the
synthetic control `absent` (descriptor alone: a root whose ref is not in the list, unreachable on a
typed step) validates the inlined membership pin per element; `headbad` (row alone) = the row arm's
second failure point: the payload exact, its attempts head nonempty with an absent root (the history
check fails after the payload matched). Regions: `m4_mp_meaning` = the frozen `logicalMeaningBy`,
`m4_mp_step` = the SW-A6 twin `logicalMeaningStep` over the step's prestate (count = the exact
`attemptCount`), each called twice (cold, warm) under `m4_mp_run`;
`tests/store/tierb/m4-probe.py mp` counts the family's loop pin (a HIT point) per call. Inputs are
built outside the region. -/

open Fvapi.Store Fvapi.Json

private def zeros (k : Nat) : String := String.ofList (List.replicate k '0')

private def hex32 (k : Nat) : String := let s := toString k; zeros (32 - s.length) ++ s

private def blob0 : BlobRef := ⟨⟨zeros 64⟩, 0⟩

private def founder : String := "founder"

private def ctx : Context :=
  ⟨⟨founder, "principal", "key", blob0, blob0⟩, 0,
    jsonObject [("caller_id", .str founder), ("route", .str "request"), ("body_mode", .str "json"),
      ("captures", blobValue blob0), ("query", blobValue blob0), ("body", blobValue blob0)]⟩

/-- One record kind per family; a distinct digest per logical ref. -/
def mpAddress : AddressMap := fun l => match l with
  | .entry e => ⟨.entryRevision, ⟨s!"entry/{e.id}/{e.revision}"⟩, 1⟩
  | .origin c i => ⟨.rowOrigin, ⟨s!"origin/{c}/{i}"⟩, 1⟩
  | .row c i r => ⟨.rowRevision, ⟨s!"row/{c}/{i}/{r}"⟩, 1⟩
  | .audit n => ⟨.requestRecord, ⟨s!"audit/{n}"⟩, 1⟩
  | .answer c i => ⟨.answer, ⟨s!"answer/{c}/{i}"⟩, 1⟩
  | .admission e => ⟨.admissionReceipt, ⟨s!"admission/{e.id}/{e.revision}"⟩, 1⟩
  | .delivery n => ⟨.deliveryReceipt, ⟨s!"delivery/{n}"⟩, 1⟩
  | .descriptor r => r

private def gen : GenOracle := fun _ _ => none

private def base : State :=
  { store := zeros 32, generation := 1, counters := {}, founder := founder }

private def origin (k : Nat) : Origin :=
  ⟨founder, hex32 k, .miss, ⟨some s!"spec-a6-{k}", none, none⟩, none, none, 0, 1⟩

private def row (k : Nat) : Row :=
  ⟨founder, hex32 k, 1, origin k, .queued, 1, none, Hist.empty, none, none, k, 0⟩

private def audit (k : Nat) : Audit := ⟨k, ctx, "request", 202, "queued"⟩

private def answer (k : Nat) : Answer :=
  ⟨founder, hex32 k, k, 0, ⟨zeros 32, 1, k, k, 0⟩, .lookup ⟨some "spec-a6", none, none⟩ none⟩

private def entryId (k : Nat) : EntryId := ⟨s!"entry-a6-{k}", 1⟩

private def entry (k : Nat) : Entry :=
  ⟨entryId k, jsonObject [("id", .str (entryId k).id),
    ("admission", refValue (mpAddress (.admission (entryId k))))]⟩

private def receipt (k : Nat) : Value := jsonObject [("caller_id", .str founder), ("n", .int k)]

private def descriptor (k : Nat) : AnyRecordRef := ⟨.challenge, ⟨s!"challenge/{k}"⟩, 1⟩

private def content : AnyRecordRef := ⟨.requestContent, ⟨"content"⟩, 1⟩

/-- An attempt-free row's history head (`HeadLocal`: count = blocks = 0, no root). -/
private def emptyHead : Value := .object [("count", .int 0), ("blocks", .int 0)]

private def other : Value := jsonObject [("caller_id", .str "other")]

/-- One family's step at size X: (the prestate, the proposal, the NEW root, its exact payload, a
wrong payload of the right kind, other records the predicate reads). -/
def mpStep (family : String) (x : Nat) :
    Option (State × State × LogicalRef × Value × Value × List (AnyRecordRef × Value)) :=
  let olds := List.range x |>.map (· + 1)
  let n := x + 1
  match family with
  | "audit" =>
    let pre := { base with audits := Hist.ofList (olds.map audit) }
    let a := audit n
    some (pre, extend pre "semantic-failure" founder [a] [] [] [] [] [] [] [], .audit n,
      auditValue content a, auditValue content { a with status := 203 },
      [(content, ctx.content)])
  | "origin" =>
    let pre := { base with origins := Hist.ofList (olds.map origin) }
    let o := origin n
    some (pre, extend pre "lookup-miss-new" founder [] [o] [] [] [] [] [] [],
      .origin founder (hex32 n),
      originValue mpAddress o, originValue mpAddress { o with created := 1 }, [])
  | "row" =>
    let pre := { base with revisions := Hist.ofList (olds.map row) }
    let r := row n
    some (pre, extend pre "lookup-miss-new" founder [] [] [r] [] [] [] [] [],
      .row founder (hex32 n) 1,
      rowValue mpAddress emptyHead r, rowValue mpAddress emptyHead { r with updated := 1 }, [])
  | "entry" =>
    let pre := { base with entries := Hist.ofList (olds.map entry) }
    let e := entry n
    some (pre, extend pre "admit" founder [] [] [] [e] [] [] [] [], .entry (entryId n), e.payload,
      jsonObject [("id", .str "other"),
        ("admission", refValue (mpAddress (.admission (entryId n))))], [])
  | "answer" =>
    let pre := { base with answers := Hist.ofList (olds.map answer) }
    let a := answer n
    some (pre, extend pre "lookup-hit" founder [] [] [] [] [a] [] [] [], .answer founder (hex32 n),
      answerValue mpAddress a, answerValue mpAddress { a with atMs := 1 }, [])
  | "admission" =>
    let pre := { base with admissions := Hist.ofList (olds.map fun k => (entryId k, receipt k)) }
    some (pre, extend pre "admit" founder [] [] [] [] [] [(entryId n, receipt n)] [] [],
      .admission (entryId n), receipt n, other, [])
  | "delivery" =>
    let pre := { base with
      counters := { operation := x }
      deliveries := Hist.ofList (olds.map fun k => (k, receipt k)) }
    some (pre, extend pre "issue-reference" founder [] [] [] [] [] [] [receipt n] [], .delivery n,
      receipt n, other, [])
  | "descriptor" =>
    let pre := { base with descriptors := Hist.ofList (olds.map descriptor) }
    some (pre, extend pre "provision" founder [] [] [] [] [] [] [] [descriptor n],
      .descriptor (descriptor n), jsonObject [("caller_id", .str founder)], other, [])
  | _ => none

def mpWorld (address : AddressMap) (root : LogicalRef) (payload : Value)
    (more : List (AnyRecordRef × Value)) : World :=
  ⟨fun _ => none, fun ref => if ref = address root then some payload
    else (more.find? (·.1 == ref)).map (·.2)⟩

/-- `kind`: the root's ref with another record kind (the arm's kind check fails first). -/
def wrongKind (address : AddressMap) (root : LogicalRef) : AddressMap := fun l =>
  let r := address l
  if l = root then { r with kind := if r.kind = .answer then .rowOrigin else .answer } else r

private def absentRef : AnyRecordRef := ⟨.challenge, ⟨"challenge/absent"⟩, 1⟩

/-- `headbad`: a nonempty attempts head (`HeadLocal`) whose root history node is absent. -/
private def badHead : Value :=
  .object [("count", .int 1), ("blocks", .int 1),
    ("root", refValue ⟨.historyNode, ⟨"node/absent"⟩, 1⟩), ("level", .int 0)]

/-- The frozen NEW-root meaning (`constructionValidStepK`'s conjunct, one root). -/
@[noinline, export m4_mp_meaning]
def mpMeaning (p : State) (address : AddressMap) (world : World) (root : LogicalRef) : Nat :=
  if logicalMeaningBy gen p address world root then 1 else 0

/-- The SW-A6 twin's NEW-root meaning over the step's prestate (`constructionValidA6K`'s conjunct,
one root). -/
@[noinline, export m4_mp_step]
def mpStepMeaning (pre p : State) (address : AddressMap) (world : World) (root : LogicalRef) :
    Nat :=
  if logicalMeaningStep gen pre p address world (fun r => attemptCount r.attempts) root then 1
  else 0

/-- Calls `region` `reps` times (cold, warm): the observer's window PARENT. -/
@[noinline, export m4_mp_run]
def mpRun (region : IO.Ref (State → AddressMap → World → LogicalRef → Nat)) (p : State)
    (address : AddressMap) (world : World) (root : LogicalRef) (reps : List Nat) :
    IO (List Nat) := do
  let mut seen : List Nat := []
  for _ in reps do
    seen := seen ++ [(← region.get) p address world root]
  return seen

private def cases : List String := ["pos", "bad", "none", "kind", "absent", "headbad"]

/-- `REGION FAMILY CASE X` ⇒ (exit code, the `m4-mp: …` line; empty on a usage error). -/
def runMode (args : List String) (reps : List Nat) : IO (UInt32 × String) := do
  let usage := "usage: frozen|step audit|origin|row|entry|answer|admission|delivery|descriptor \
    pos|bad|none|kind|absent|headbad X [--plant-exit|--plant-once] [--status FILE]"
  match args with
  | [region, family, case, xText] =>
    let some x := xText.toNat? | do IO.eprintln usage; return (2, "")
    let some (pre, p, root, good, wrong, more) := mpStep family x | do
      IO.eprintln usage; return (2, "")
    unless (region == "frozen" || region == "step") && cases.contains case &&
        !(case == "kind" && family == "descriptor") &&
        !(case == "absent" && family != "descriptor") &&
        !(case == "headbad" && family != "row") do
      IO.eprintln usage; return (2, "")
    let address := if case == "kind" then wrongKind mpAddress root else mpAddress
    let target := if case == "absent" then LogicalRef.descriptor absentRef else root
    let payload := if case == "bad" then wrong
      else if case == "headbad" then
        (match p.revisions.getLast? with
         | some r => rowValue mpAddress badHead r
         | none => good)
      else good
    let full := mpWorld address target payload more
    let world : World := if case == "none" then
        { full with records := fun ref => if ref = address target then none else full.records ref }
      else full
    -- each region's ref built from the export itself (a ref to an `if` of function type left the
    -- exported bodies unreferenced: the linker dropped them and the observer could not attach)
    let seen ← if region == "step" then do
        let cell ← IO.mkRef (mpStepMeaning pre)
        mpRun cell p address world target reps
      else do
        let cell ← IO.mkRef mpMeaning
        mpRun cell p address world target reps
    return (0, s!"m4-mp: {family} {case} X={x} results={seen}")
  | _ => IO.eprintln usage; return (2, "")

/-- `runMode` + its line on stdout; `--status FILE` (last) also writes `<line> rc=<exit>` to FILE
as the final act (the runner's status check: bpftrace's exit code never carries the probe's).
Qualification plants: `--plant-exit` turns a clean exit into 3; `--plant-once` calls the region
once. -/
def main (args : List String) : IO UInt32 := do
  let (args, status) := match args.reverse with
    | file :: "--status" :: rest => (rest.reverse, some file)
    | _ => (args, none)
  let (args, plant) := match args.reverse with
    | "--plant-exit" :: rest => (rest.reverse, "exit")
    | "--plant-once" :: rest => (rest.reverse, "once")
    | _ => (args, "")
  let (rc, line) ← runMode args (if plant = "once" then [0] else [0, 1])
  let rc : UInt32 := if plant = "exit" && rc == 0 then 3 else rc
  unless line.isEmpty do IO.println line
  if let some file := status then IO.FS.writeFile file s!"{line} rc={rc}\n"
  return rc
