import Fvapi.Serve.Types
import Fvapi.Store.DevRender
import Fvapi.Store.Engine

/-! One check over a running service (`docs/contracts/U10-check.md` E2–E5): the look at the root,
the work outside this process, the one command that puts it on record, then the answer. What each of
these says = `Fvapi.Check.Answer`. Over any `Means`: the program's are the engine + the workers
(`Fvapi.Serve.House`), the claims' a written record. -/
namespace Fvapi.Serve.Checking

open Fvapi.Json Fvapi.Store
open Fvapi.Check (Ask Done Draft Ended Job Made)

/-- What a check asks of everything outside it. -/
structure Means (m : Type → Type) where
  /-- What is seen of the newest root. -/
  look : {α : Type} → (SealedRoot → α) → m (Except RuntimeError α)
  /-- A command of its own, made over the root that its turn finds (`Engine.submitAlone`), + what
  came of it; `none` = nobody is left who would say. -/
  record : (charge : Nat) → (SealedRoot → Except Value (List Session.Source × Value)) →
    m (Except RuntimeError (Option Engine.Answer))
  /-- A worker runs the program, then has a certificate made. -/
  work : Job → ByteArray → m Done
  /-- The request's time is not over + nobody has stopped the service. -/
  still : m Bool
  /-- For the record of events. -/
  tell : String → List (String × Value) → m Unit
  /-- For the record of the request. -/
  note : List (String × Value) → m Unit

private def failed (error : RuntimeError) (unsure : Bool := false) : Outcome :=
  .failed (DevRender.runtimeError error) unsure

private def busy (why : String) : Outcome := failed (.busy why)

/-- What a command of its own came to. -/
inductive Settled where
  | done
  /-- An entry has come since the first look. -/
  | stale
  | failed (outcome : Outcome)

def settledBy : Except RuntimeError (Option Engine.Answer) → Settled
  | .error error => .failed (Checking.failed error)
  | .ok (some (.settled told _)) => match member told "error" with
    | none => .done
    | some error => .failed (.failed error (textAt error "status" == "indeterminate"))
  | .ok (some (.refused error)) =>
    if textAt error "tag" == "stale_basis" then .stale else .failed (.failed error false)
  | _ => .failed (Checking.failed .unavailable true)

/-- The program's fault, in a word: nothing of the input. -/
private def faulty (why : String) : Outcome :=
  .failed (.object [("tag", .str "checker"), ("why", .str why)]) false

/-- B4: the answer that the program gave, or the word for its fault. -/
def answered (ended : Ended) (line : ByteArray) : Except String (FvapiKit.Verdict × Value) :=
  match ended.why, Check.taken line with
  | some why, _ => .error why
  | none, none => .error "output"
  | none, some (verdict, output) =>
    if Check.outputLimit < (Json.print output).size then .error "output"
    else .ok (verdict, output)

/-- B4 + D4: what a worker brought, or why there is no answer. -/
def madeBy : Done → Except Outcome Made
  | .none | .lost => .error (busy "workers")
  | .ran ended line tried => match answered ended line with
    | .error why => .error (faulty why)
    | .ok (verdict, output) => .ok { verdict, output, known := Check.knownBy tried }

/-- What the founder hears of it: a fault of the program; D4's alarm + what kept a certificate from
being one, causes alone. `wanted` = a certificate was. -/
def heard (wanted : Bool) : Done → List (String × List (String × Value))
  | .none | .lost => []
  | .ran ended line tried => match answered ended line with
    | .error why => [("checker", [("why", .str why)])]
    | .ok _ =>
      if !wanted || Check.knownBy tried matches .certificate _ then [] else
        let causes := match tried with
          | none => ["lost"]
          | some one => if one.causes.isEmpty then ["nameless"] else one.causes
        [("certificate", [
          ("why", .str (if causes.any Check.refusals.contains then "refused" else "none")),
          ("causes", .arr (causes.map .str))])]

/-- E6: numbers, 0 ms where nobody made a certificate or its worker is gone. -/
private def noted : Done → List (String × Value)
  | .ran ended _ tried =>
    let status := match Check.knownBy tried with
      | .certificate _ => "kernel_certificate"
      | .compiled => "compiled_evaluation"
      | .failed => "failed"
    [("verification", .str status), ("program_ms", .int ended.ms),
      ("certificate_ms", .int ((tried.map (·.ms)).getD 0))]
  | _ => []

/-- The first look: why there is nothing to check, with the charge of the command that says so; or
the entry, its checker's name. -/
def first (ask : Ask) (root : SealedRoot) : Sum (Wire.Failure × Nat) (Entry × String) :=
  match Check.look root ask with
  | .refused why => .inl (why, Engine.chargeOf ask.sources
      (Check.refusal ask why (Check.widest root.state)))
  | .checker entry declaration => .inr (entry, declaration)

/-- The answer's command but for the root of its turn, with its charge. -/
def drafted (hash : Hash) (ask : Ask) (entry : Entry) (made : Made) (root : SealedRoot) :
    Except RuntimeError (Draft × Nat) := do
  unless Check.stands ask entry root do throw (.busy "catalog")
  let draft ← Check.draft hash root ask entry made
  return (draft, Engine.chargeOf draft.sources (draft.over (Check.widest root.state)))

section

variable {m : Type → Type} [Monad m] (hash : Hash) (means : Means m)

/-- `budget` = how many ms a certificate may take; `attempts` bounds how often an admission in
between starts the check over. -/
def check (budget : Nat) (ask : Ask) : (attempts : Nat) → m Outcome
  | 0 => return busy "catalog"
  | attempts + 1 => do
    unless ← means.still do return busy "time"
    match ← means.look (first ask) with
    | .error error => return failed error
    | .ok (.inl (why, charge)) =>
      match settledBy (← means.record charge (Check.refusing ask why)) with
      | .done =>
        unless ← means.still do return failed (.busy "time") (unsure := true)
        return .told (refusal .check why).1 (refusal .check why).2
      | .stale => check budget ask attempts
      | .failed outcome => return outcome
    | .ok (.inr (entry, declaration)) =>
      let archive := textAt (field entry.payload "archive") "sha256"
      let done ← means.work ⟨archive, declaration, ask.input.size, budget⟩ ask.input
      (heard (budget != 0) done).forM fun (name, members) => means.tell name members
      match madeBy done with
      | .error outcome => return outcome
      | .ok made =>
        means.note (noted done)
        unless ← means.still do return busy "time"
        match (← means.look (drafted hash ask entry made)).bind id with
        | .error error => return failed error
        | .ok (draft, charge) =>
          match settledBy (← means.record charge (Check.settling ask entry draft)) with
          | .done =>
            unless ← means.still do return failed (.busy "time") (unsure := true)
            return .told 200 (Check.reply hash ask entry made)
          -- Only another store than this one could say so (`Check.stands`).
          | .stale => return busy "catalog"
          | .failed outcome => return outcome

end

end Fvapi.Serve.Checking
