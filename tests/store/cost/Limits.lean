import Fvapi.Store.Profile
import tests.store.cost.Gauge
import tests.store.native.Library

/-! The service's limits over a store (contract `docs/contracts/U4C-load.md` § 4 P1–P3): the largest
commands that a client can send are taken on, alone + behind a full turn of others, + do their work;
with one limit halved a command that set it is refused, by that limit's name. The steps are the
engine's (`SessionOf.submit`, `run`, `publish`), the calls the machine's.
  fvapi-store-load limits DIR EVENTS    EVENTS = steps of attempts behind the rows that it wears out
The bounds also over the same root behind as many single commits as two years can bring (`aged`).
Plant `limit` = the batch's bound one step too small. -/
namespace tests.store.cost

open Fvapi.Json Fvapi.Sys Fvapi.Store Fvapi.Store.DevRuntime Fvapi.Store.Session
open tests.store.native tests.store.native.Engine

/-- Operations of two years, each a commit of its own. -/
private def twoYears : Nat := 802816

private def aged (root : SealedRoot) : SealedRoot :=
  let head (head : Head) : Head :=
    { head with count := head.count + twoYears, blocks := head.blocks + twoYears }
  let layout := root.layout
  { root with layout := { layout with
      authority := head layout.authority, requests := head layout.requests
      answers := head layout.answers, changes := head layout.changes } }

private def sound {α : Type} (what : String) : Except Trap α → IO α
  | .ok value => return value
  | .error (.capability name) => throw (IO.userError s!"{what}: {name}")
  | .error .usage => throw (IO.userError s!"{what}: usage")

section

variable [ModelOps.Host Held] [Fixtures Held]

private structure Owner where
  backend : Backend
  outside : Engine.Outside

private def Owner.performed (owner : Owner) (response : Except Trap Native.Response) :
    IO Native.State := do
  let response ← sound "a step" response
  let (state, reply) ← sound "a call" (← Native.completed owner.outside.perform response.state)
  if let some error := (reply.getD response.reply).error? then
    throw (IO.userError s!"a run: {shown error}")
  return state

/-- The session that has taken it on, or by which limit it was refused. -/
private def Owner.taken (owner : Owner) (session : SessionOf Held) (submission : Submission) :
    IO (Except String (SessionOf Held)) := do
  match ← sound submission.tag
      (session.submit owner.backend submission.sources submission.command) with
  | .ok session => return .ok session
  | .error error =>
    check s!"{submission.tag}: {shown error}" (textAt error "tag" == "busy")
    return .error (textAt error "resource")

private def Owner.must (owner : Owner) (session : SessionOf Held) (submission : Submission) :
    IO (SessionOf Held) := do
  match ← owner.taken session submission with
  | .ok session => return session
  | .error resource => throw (IO.userError s!"{submission.tag}: refused {resource}")

/-- All that waits runs: what came of each. -/
private partial def Owner.settled (owner : Owner) (session : SessionOf Held)
    (before : List Value := []) : IO (SessionOf Held × List Value) := do
  if session.carried.isEmpty then return (session, before)
  let state ← owner.performed (session.run owner.backend)
  let (session, answers) ← sound "answers" { session with state }.publish
  check "a run without an answer" !answers.isEmpty
  owner.settled session (before ++ answers.map Prod.snd)

private def tag (outcome : Value) : String :=
  match member outcome "error" with
  | some error => "error " ++ shown error
  | none => textAt (field outcome "result") "tag"

private def Owner.one (owner : Owner) (session : SessionOf Held) (submission : Submission)
    (wanted : String) : IO (SessionOf Held × Value) := do
  let (session, outcomes) ← owner.settled (← owner.must session submission)
  let outcome := outcomes.headD .null
  check s!"{submission.tag}: {tag outcome}, not {wanted}" (tag outcome == wanted)
  return (session, field outcome "result")

private def stateIn (session : SessionOf Held) : IO Fvapi.Store.State := do
  let some root := session.state.root | throw (IO.userError "no root")
  return root.state

/-- The `event`-th step of a row's attempts: odd = it is claimed, even = given back. -/
private def stepOf (event : Nat) : Attempt :=
  let claim : Attempt := ⟨(event + 1) / 2, 1, event, .active, 0, 10, none⟩
  if event % 2 = 1 then claim else { claim with version := 2, state := .released, ended := some 5 }

/-- A new row with `events` steps of attempts behind it: its id + revision. -/
private def Owner.worn (owner : Owner) (session : SessionOf Held) (name : String) (events : Nat) :
    IO (SessionOf Held × String × Nat) := do
  let (session, result) ← owner.one session (miss name name (← stateIn session)) "answer"
  let row := textAt (field (field result "row") "payload") "id"
  let mut session := session
  for event in [1:events + 1] do
    session ← owner.must session (attempt s!"{name}.{event}" row event (stepOf event))
    if event % 64 = 0 || event = events then
      let (next, outcomes) ← owner.settled session
      if let some outcome := outcomes.find? (tag · != "updated") then
        throw (IO.userError s!"{name}: {tag outcome}")
      session := next
  return (session, row, events + 1)

/-! P1: the largest command of each kind that the wire's caps let in. -/

/-- A text of `n` characters that takes six bytes each to print. -/
private def control (n : Nat) : String := "".pushn '\x01' n

/-- The most that an entry says of its functions' code (E-A86). -/
private def widestCode : Value :=
  let numbers := ["imports", "data_bytes", "start", "call_ctors", "apply_data_relocs", "initialize"]
  .object (numbers.map (·, .int 9007199254740991) ++ [("segments", .str ("".pushn '1' 1024)),
    ("functions", .arr (List.replicate 32 (.object [("name", .str (control 256)),
      ("fingerprint", .str ("cf1:" ++ "".pushn 'f' 64)),
      ("things", .str (String.join (List.replicate 1024 "f1 ")))])))])

/-- The longest name of a declaration in print. -/
private def quotes : String := "".pushn '"' 1024

/-- `open_` = a queued row, `worn` = another, each behind as many steps of attempts as one may have:
id + revision. The last three go on with the second one's row, in this order. -/
private def largest (name : String) (state : Fvapi.Store.State) (entry : Shelved)
    (answer : Submission) (open_ worn : String × Nat) (now generation : Nat) :
    List (String × Submission) :=
  let whole := Value.object [("spec_id", .str (name.pushn 'k' 100)),
    ("artifact_sha256", .str (sha256 name.toUTF8).hex),
    ("statement_digest", .str ("sd1:" ++ (sha256 name.toUTF8).hex))]
  let resolving := resolve s!"{name}.resolve" worn.1 worn.2 (some (control 65536))
  let audit := resolving.audit
  let claim := stepOf worn.2
  let closed : Attempt :=
    { claim with version := 2, event := worn.2 + 1, state := .closed, ended := some 5 }
  [("created", requestOf s!"{name}.request" [("statement", .str (control 65536)),
      ("note", .str (control 65536)), ("idempotency_key", .str (name.pushn 'k' 64))]),
    ("answer", missOf s!"{name}.miss" whole state),
    ("answer", hit s!"{name}.hit" state entry),
    ("answer", checked s!"{name}.check" state entry ⟨.replicate 65536 1⟩),
    ("issued", issue answer entry 7),
    ("recorded_failure", failure s!"{name}.failure"),
    ("provisioned", provision (name ++ control 40000)),
    ("noop", nothing),
    ("updated", decline s!"{name}.decline" open_.1 open_.2 (control 4096)),
    ("updated", resolving.also [("resolved", .object [("statement", .str (control 65536)),
      ("request", refValue ⟨.requestRecord, sha256 audit, audit.size⟩)])]),
    ("updated", attempt s!"{name}.claim" worn.1 (worn.2 + 1) claim),
    ("admitted", (admit s!"{name}.admit" name 1 256 now generation
      (archive := some ⟨.replicate 67000000 7⟩)
      (closes := some (worn.1, worn.2 + 2, closed)) (name := quotes)
      (code := some widestCode)).1)]

private def withLimits (session : SessionOf Held) (limits : Limits) : SessionOf Held :=
  { session with state := { session.state with
      config := session.state.config.map fun config => { config with limits } } }

/-- `count` small commands that wait. -/
private def Owner.turn (owner : Owner) (session : SessionOf Held) (count : Nat) (name : String) :
    IO (Except String (SessionOf Held)) := do
  let mut session := session
  for n in [0:count] do
    match ← owner.taken session (small s!"{name}.{n}") with
    | .ok next => session := next
    | .error resource => return .error resource
  return .ok session

/-- The least power of two for `batchRetainedBytes` that takes the submission on, none below `from_`
tried: its exponent. -/
private def Owner.least (owner : Owner) (session : SessionOf Held) (submission : Submission)
    (from_ : Nat := 26) : IO Nat := do
  for power in [from_:36] do
    let limits := { Engine.service with
      batchRetainedBytes := 2 ^ power, queueRetainedBytes := 2 ^ (power + 1) }
    match ← owner.taken (withLimits session limits) submission with
    | .ok _ => return power
    | .error resource =>
      check s!"{submission.tag}: refused {resource}" (resource == "batch_retained_bytes")
  throw (IO.userError s!"{submission.tag}: no limit takes it on")

private def Owner.limits (owner : Owner) (session : SessionOf Held) (events : Nat) : IO Unit := do
  let name := s!"limit{(← stateIn session).generation}"
  -- The entry with most targets, an answer of its own for it, two rows with their attempts.
  let state ← stateIn session
  let widest := state.entries.newest.foldl (init := none) fun widest entry =>
    let entry := Shelved.of entry.payload
    match widest with
    | some (other : Shelved) =>
      if other.targets.length < entry.targets.length then some entry else widest
    | none => some entry
  let some entry := widest | throw (IO.userError "a store without a library")
  let answer := hit s!"{name}.asked" state entry
  let (session, _) ← owner.one session answer "answer"
  let (session, open_, revision) ← owner.worn session s!"{name}.open" events
  let (session, worn, last) ← owner.worn session s!"{name}.worn" events
  let mut session := session
  let mut most := 0
  let mut reply := 0
  let count := (largest name state entry answer (open_, revision) (worn, last) 0 1).length
  for at_ in [0:count] do
    let state ← stateIn session
    let some config := session.state.config | throw (IO.userError "no configuration")
    let now := config.clock
    let some (wanted, submission) := (largest name state entry answer (open_, revision) (worn, last)
      now (state.generation + 1))[at_]? | throw (IO.userError "a command")
    let full ← match ← owner.turn session (Engine.service.queueCommands - 1) s!"{name}.{at_}" with
      | .ok full => pure full
      | .error resource => throw (IO.userError s!"a full turn: refused {resource}")
    let some root := session.state.root | throw (IO.userError "no root")
    let old := { session with state := { session.state with root := some (aged root) } }
    let alone ← owner.least session submission
    let behind ← owner.least full submission alone
    let late ← owner.least old submission alone
    discard <| owner.must full submission
    let start ← IO.monoMsNow
    let (next, _) ← owner.one session submission wanted
    IO.println s!"limits of={submission.tag} generation={state.generation} alone={2 ^ alone} \
      behind={2 ^ behind} aged={2 ^ late} reply={DevReply.reservation submission.command} \
      run_ms={(← IO.monoMsNow) - start}"
    most := max most (2 ^ max behind late)
    reply := max reply (DevReply.reservation submission.command)
    session := next
  -- Each limit stands at the least power of two that takes what set it.
  let limits := if ← planted "limit" then
      { Engine.service with batchRetainedBytes := Engine.service.batchRetainedBytes / 2 }
    else Engine.service
  check s!"batch_retained_bytes: {most} is needed, {limits.batchRetainedBytes} is set"
    (most = limits.batchRetainedBytes)
  check s!"reply bytes: {reply} for one" (reply * limits.queueCommands ≤ limits.queueReplyBytes &&
    limits.queueReplyBytes / 2 < reply * limits.queueCommands)
  let halved := { limits with queueCommands := 128, batchCommands := 128 }
  match ← owner.turn (withLimits session halved) 256 s!"{name}.half" with
  | .error "queue_commands" => pure ()
  | .error resource => throw (IO.userError s!"half a queue: refused {resource}")
  | .ok _ => throw (IO.userError "half a queue takes a full turn")
  IO.println s!"limits needed={most} set={limits.batchRetainedBytes} commands={count}"

end

def limitsOf (root : Files.RootPath) (events : Nat) : IO Unit :=
  let settings := Engine.Settings.service root
  letI := Engine.host settings
  letI := Engine.fixtures
  do
    let owner : Owner := ⟨Backend.native root, (← Engine.Outside.system)⟩
    let config := Engine.config settings settings.limits (← owner.outside.wall)
    let session : SessionOf Held := { state := { config := some config } }
    let state ← owner.performed (session.begin owner.backend "open" [])
    let session := { session with state := { state with config := some config } }.rest
    owner.limits session events
    discard <| owner.performed (session.close owner.backend)

end tests.store.cost
