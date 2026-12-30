import FvapiRef.Store.ReadValues
import tests.store.native.Library
import tests.store.native.Rig

/-! The engine under a test's hand (contract `docs/contracts/U4B-native.md` § 5): many callers, a
clock, candidates + answers of the kernel that the test decides, and the test driver's pure backend
as the serial oracle: the same commands again, one batch per generation, must give the same answers
+ the same root, byte for byte. In `FVAPI_NATIVE_DIR`, else `/dev/shm` or `/tmp`.
  fvapi-store-engine-probe [NAME ...]        the cases, or those whose name contains a NAME
  fvapi-store-engine-probe recorded          a driver's session from stdin (engine-kinds.py)
rc 0 | 1 a case failed | 3 a case hung. -/
namespace tests.store.native.Engine

open Fvapi.Json Fvapi.Sys Fvapi.Store

/-! The oracle. -/

structure Told where
  submission : Submission
  outcome : Value
  generation : Nat
  /-- When it was submitted + answered. -/
  first : Nat
  last : Nat
  alone : Bool := false

abbrev Pure := DevRuntime.State

def frame (state : Pure) (operation : String) (fields : List (String × Value))
    (attachments : List DevProtocol.Attachment := []) : IO (Pure × Except Value Value) := do
  let header := Value.object ([("op", .str operation),
    ("blobs", .arr (attachments.map fun _ => .object []))] ++ fields)
  match DevRuntime.dispatch .pure state ⟨header, attachments⟩ with
  | .error _ => throw (IO.userError s!"oracle: {operation} is no frame")
  | .ok response => return (response.state, match member response.header "error" with
    | some error => .error error
    | none => .ok (field response.header "result"))

def framed (state : Pure) (operation : String) (fields : List (String × Value))
    (attachments : List DevProtocol.Attachment := []) : IO (Pure × Value) := do
  match ← frame state operation fields attachments with
  | (state, .ok result) => return (state, result)
  | (_, .error error) => throw (IO.userError s!"oracle: {operation}: {shown error}")

private def attachment : String := fixedHex 1

private def brought (state : Pure) : Session.Source → IO Pure
  | .blob bytes => return (← framed state "stage" [("class", .str "blob"),
      ("id", .str attachment)] [⟨attachment, bytes⟩]).1
  | .record kind bytes => return (← framed state "stage" [("class", .str "record"),
      ("id", .str attachment), ("kind", .str (kindName kind))] [⟨attachment, bytes⟩]).1

/-- Generation + tag of every command that left a trace, in the order of their operations. -/
def orderOf (state : State) : List (Nat × String) :=
  let tags : Std.HashMap Nat String := state.audits.newest.foldl (init := {}) fun tags audit =>
    tags.insert audit.ordinal audit.context.actor.credential
  state.authority.newest.reverse.map fun event =>
    (event.generation, (event.roots.findSome? fun | .audit n => tags[n]? | _ => none).getD "?")

/-- The commands `told` lists, run again from an empty store: the state after each generation. A
command without an effect goes to the end of its generation. `pages` = candidates for cursors. -/
def replay (limits : Limits) (events : List Event) (final : SealedRoot) (told : Array Told)
    (pages : List String := []) : IO (Array Pure) := do
  let first :: later := runsOf events | throw (IO.userError "oracle: no run")
  let config : DevConfig.Config := {
    clock := first.wall, monotonic := 0
    ids := (later.flatMap Run.drawn).map .candidate
    cursors := pages.map .candidate, temporaries := []
    instances := (first.drawn.take 1).map .candidate
    allow := true, filesystem := .renameNoReplace
    observationEvents := 0, observationBytes := 0, observationWindows := 0
    limits := { limits with
      queueRetainedBytes := maxNumber, batchRetainedBytes := maxNumber
      queueCommands := 1024, batchCommands := 1024
      queueReplyBytes := maxNumber, replyBytes := maxNumber } }
  let (state, _) ← framed { config := some config } "init" [("store_id", .str storeId),
    ("founder", .str founder)]
  let order := orderOf final.state
  let byTag : Std.HashMap String Told := told.foldl (init := {}) fun map told =>
    map.insert told.submission.tag told
  check "two submissions with one tag" (byTag.size == told.size)
  let selected := later.filter Run.selected
  check s!"{selected.length} selections, generation {final.state.generation}"
    (selected.length == final.state.generation)
  let effects := told.filter fun told => present told.outcome "result"
  check s!"{effects.size} answers with an effect, {order.length} operations"
    (effects.size == order.length)
  let mut state := state
  let mut states := #[]
  let mut latest := 0
  let mut position := 0
  for generation in [0:final.state.generation + 1] do
    let serial ← (order.filter (·.1 == generation)).mapM fun (_, tag) => do
      let some told := byTag[tag]? | throw (IO.userError s!"an operation nobody asked for: {tag}")
      return told
    -- What was answered before another was asked comes before it.
    for told in serial do
      check s!"{told.submission.tag} runs too late" (latest ≤ told.last)
      latest := max latest told.first
    let others := told.filter fun told =>
      told.generation == generation && !present told.outcome "result"
    let group := serial ++ others.toList
    for told in serial do
      if let some answer := member (field told.outcome "result") "answer" then
        check s!"{told.submission.tag}: not at operation {position}"
          (numberAt (field (field answer "payload") "basis") "decision_operation" == position)
      position := position + 1
      -- A refused command makes no generation: one of a later run is in the group, no company.
      check s!"{told.submission.tag}: not alone" (!told.alone || serial.length == 1)
    if generation ≠ 0 then
      let some run := selected[generation - 1]? | throw (IO.userError "oracle: no such run")
      state := (← framed state "clock" [("clock_ms", .int run.wall), ("monotonic_ms", .int 0)]).1
    unless group.isEmpty do
      for told in group do
        for source in told.submission.sources do state ← brought state source
      let (next, result) ← framed state "batch"
        [("commands", .arr (group.map (·.submission.command)))]
      state := next
      for (told, outcome) in group.zip (arrayAt result "results") do
        check s!"{told.submission.tag}: {shown told.outcome}, serially {shown outcome}"
          (told.generation == generation && told.outcome == outcome)
    states := states.push state
  let some root := state.root | throw (IO.userError "oracle: no root")
  check "another root than the serial one" (root.current == final.current)
  return states

/-! Cases. -/

private def rootOf (engine : Engine) : IO SealedRoot := view engine fun pin => pin.root

private def rowOf (outcome : Value) : Value :=
  field (field (field outcome "result") "row") "payload"

private def query (collection : String) (filter : Value := .object []) (limit : Nat := 1000)
    (budget : Nat := 1048576) : Engine.Query := ⟨founder, collection, filter, limit, budget⟩

/-- Every page of a collection: the generation it stands for + its items. -/
private partial def walk (engine : Engine) (query : Engine.Query) : IO (Nat × List Value) := do
  let rec more (page : Except RuntimeError Value) (items : List Value) :
      IO (Nat × List Value) := do
    match page with
    | .error error => throw (IO.userError s!"page: {shown (DevRender.runtimeError error)}")
    | .ok page =>
      let items := items ++ arrayAt page "items"
      match member page "next_cursor" with
      | some (.str cursor) => more (← engine.continuePage cursor query) items
      | _ => return (numberAt (field page "snapshot") "generation", items)
  more (← engine.page query) []

/-- One caller: every kind of outcome, one after the other. -/
private def caller (engine : Engine) (all : IO.Ref (Array Told)) (who steps : Nat) : IO Unit := do
  let mut mine := ""
  for step in [0:steps] do
    let round := step / 10
    let tag := s!"c{who}.{step}"
    let shared := s!"example : {round} = {round} := rfl"
    let first ← IO.monoNanosNow
    let (submission, answer) ← if step % 10 = 8 then do
        let answer ← answerOf (← sendAlone engine (timely tag))
        let .settled outcome generation := answer |
          throw (IO.userError s!"{tag}: {tagOf answer}")
        pure (timely tag (numberAt (rowOf outcome) "updated_ms") generation, answer)
      else do
        let submission ← match step % 10 with
          | 1 => pure (request tag shared (some s!"key-{round}"))
          | 2 => pure (small tag (some s!"key-{round}"))
          | 3 => pure (miss tag s!"spec.{round}" (← rootOf engine).state)
          | 4 | 5 => pure (decline tag mine 1)
          | 6 => pure (small tag).lacking
          | 7 => pure (failure tag)
          | _ => pure (small tag)
        pure (submission, ← ask engine submission)
    let last ← IO.monoNanosNow
    match answer with
    | .settled outcome generation =>
      all.modify (·.push ⟨submission, outcome, generation, first, last, step % 10 = 8⟩)
      if step % 10 = 0 then mine := textAt (rowOf outcome) "id"
      check s!"{tag}: no view of its generation" (generation ≤ (← rootOf engine).state.generation)
    | _ => pure ()
    match step % 10 with
      | 1 => check tag (["created", "replay"].contains (tagOf answer))
      | 2 => expect tag "error idempotency_mismatch" answer
      | 3 => expect tag "answer" answer
      | 4 => expect tag "updated" answer
      | 5 => check s!"{tag}: {tagOf answer}" ((tagOf answer).startsWith "error ")
      | 6 => expect tag "refused caller_reference" answer
      | 7 => expect tag "recorded_failure" answer
      | _ => expect tag "created" answer

/-- `callers` at once, two readers beside them. -/
private def crowd (callers steps : Nat) (limits : Limits := limits) (root : Files.RootPath) :
    IO Unit := do
  -- A page's cursor stays until it expires ⇒ the readers' time goes on.
  let limits := { limits with cursorHandles := 65536, cursorBytes := maxNumber }
  let rig ← Rig.new root
  let engine ← begun rig limits
  let all ← IO.mkRef (#[] : Array Told)
  let over ← IO.mkRef false
  let walks ← IO.mkRef (#[] : Array (Nat × List Value))
  let readers ← (List.range 2).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut seen := none
    while !(← over.get) do
      let (generation, items) ← walk engine (query "rows" (limit := 7))
      check "a reader went back" (seen.all (· ≤ generation))
      if seen ≠ some generation then walks.modify (·.push (generation, items))
      seen := some generation
      rig.monotonic.modify (· + 1000)
  let submitters ← (List.range callers).mapM fun who =>
    IO.asTask (prio := .dedicated) (caller engine all who steps)
  for task in submitters do IO.ofExcept (← IO.wait task)
  over.set true
  for task in readers do IO.ofExcept (← IO.wait task)
  let final ← rootOf engine
  let health ← engine.health
  check "somebody is still inside" (health.waiting == 0 && health.readers == 0)
  check s!"{health.held} objects held, {health.objects} reached, {final.data.objectCount} in a view"
    (health.held == health.objects && final.data.objectCount == health.objects)
  ended engine
  let states ← replay limits (← rig.events.get) final (← all.get)
  for (generation, items) in ← walks.get do
    let some root := (states[generation]?).bind (·.root) | throw (IO.userError "no such root")
    let whole ← must "rows" (readCollection root root.data founder "rows" (.object []) none sha256)
    check s!"pages of generation {generation}" (items == whole)
  let runs := (runsOf (← rig.events.get)).length - 1
  IO.println s!"    {(← all.get).size} commands in {runs} runs, {(← walks.get).size} walks"

/-- Pages one after the other = the driver's own over the same root, whole replies. -/
private def pages (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let limits := { limits with cursorHandles := 8192, cursorBytes := maxNumber }
  let engine ← begun rig limits
  let all ← IO.mkRef (#[] : Array Told)
  caller engine all 1 30
  let final ← rootOf engine
  let handles := (List.range 8192).map fun n => Fvapi.Hash.hex (handle n)
  let states ← replay limits (← rig.events.get) final (← all.get) handles
  let some state := states.back? | throw (IO.userError "no state")
  let (state, _) ← framed state "pin" [("pin", .str (fixedHex 9))]
  let some row := final.state.revisions.getLast? | throw (IO.userError "no row")
  let keys := Value.object [("spec_id", .str "spec.1")]
  let queries : List (String × Value) := [("requests", .object []), ("rows", .object []),
    ("rows", .object [("state", .str "declined")]), ("rows", .object [("state", .str "wrong")]),
    ("answers", .object []), ("catalog", .object []), ("changes", .object [("since", .int 3)]),
    ("rows_index", .object []), ("open-miss", .object [("keys", keys)]),
    ("idempotency", .object [("key", .str "key-0")]), ("entries", .object []),
    ("entry-heads", .object [("id", .str "nobody")]),
    ("attempts", .object [("row", .str row.id), ("revision", .int row.revision)]),
    ("attempts", .object [("row", .str row.id), ("revision", .int 99)]),
    ("key_matches", .object [("keys", keys), ("key_name", .str "spec_id")])]
  let mut state := state
  let mut compared := 0
  for (collection, filter) in queries do
    for limit in [1, 3, 1000, 1001] do
      for budget in [1, 5000, 1048576] do
        for position in [0, 2] do
          let query := query collection filter limit budget
          let fields := [("collection", .str collection), ("caller", .str founder),
            ("filter", filter), ("limit", .int limit), ("byte_budget", .int budget)]
          let mut mine ← engine.page query position
          let mut (next, theirs) ← frame state "page" (("pin", .str (fixedHex 9)) ::
            optionalValue "position" Value.int (if position = 0 then none else some position) ++
              fields)
          state := next
          repeat
            compared := compared + 1
            check s!"{collection} {shown filter} {limit} {budget} {position}"
              (match mine, theirs with
                | .ok mine, .ok theirs => mine == theirs
                | .error mine, .error theirs => DevRender.runtimeError mine == theirs
                | _, _ => false)
            let .ok page := mine | break
            let some (.str cursor) := member page "next_cursor" | break
            mine ← engine.continuePage cursor query
            (next, theirs) ← frame state "page" (("cursor", .str cursor) :: fields)
            state := next
  -- A cursor is its caller's + its collection's, for as long as it lives.
  let page ← must "page" (← engine.page (query "rows" (limit := 1)))
  let cursor := textAt page "next_cursor"
  refusal "another collection" (.semantic .invalid)
    (← engine.continuePage cursor (query "answers"))
  refusal "another filter" (.semantic .invalid)
    (← engine.continuePage cursor (query "rows" (.object [("state", .str "queued")])))
  rig.monotonic.set (limits.cursorLifetime - 1)
  let _ ← must "alive" (← engine.continuePage cursor (query "rows"))
  rig.monotonic.set limits.cursorLifetime
  refusal "expired" (.semantic .invalid) (← engine.continuePage cursor (query "rows"))
  ended engine
  IO.println s!"    {compared} pages"

/-- While a commit is held in the kernel readers read + callers submit; answers in order. -/
private def held (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig
  let _ ← ask engine (small "a")
  let _ ← ask engine (small "b")
  let page ← must "page" (← engine.page (query "rows" (limit := 1)))
  let (reached, go) ← rig.hold writes
  let first ← send engine (small "c")
  let _ ← IO.wait reached
  let second ← send engine (small "d")
  let third ← send engine (small "e").lacking
  check "the inbox counts them" ((← engine.health).waiting == 2)
  check "a view waits for no commit" ((← rootOf engine).state.generation == 2)
  check "neither does a walk" ((← walk engine (query "rows" (limit := 1))).2.length == 2)
  let _ ← must "a cursor" (← engine.continuePage (textAt page "next_cursor") (query "rows"))
  for ticket in [first, second, third] do
    check "an answer before its commit" !(← IO.hasFinished ticket.answer)
  -- A view that is held sees its own root to the end, the owner goes on.
  let (slow, free) ← slowly engine (·.root.state.revisions.length)
  go
  expect "c" "created" (← answerOf first)
  check "its root shows first" (2 < (← rootOf engine).state.generation)
  expect "d" "created" (← answerOf second)
  expect "e" "refused caller_reference" (← answerOf third)
  check "two runs" ((← generationOf "d" (← answerOf second)) == 4)
  free
  check "the old root" ((← IO.ofExcept (← IO.wait slow)) == 2)
  ended engine

private def cancels (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig
  let (reached, go) ← rig.hold writes
  let taken ← send engine (small "a")
  let _ ← IO.wait reached
  let waiting ← send engine (small "b")
  check "taken on already" !(← taken.cancel)
  check "still in the inbox" (← waiting.cancel)
  check "twice" !(← waiting.cancel)
  expect "b" "cancelled" (← answerOf waiting)
  go
  expect "a" "created" (← answerOf taken)
  check "after its answer" !(← taken.cancel)
  expect "c" "created" (← ask engine (small "c"))
  check "nothing of the cancelled one" ((orderOf (← rootOf engine).state).map (·.2) == ["a", "c"])
  let refused ← send engine (small "d").lacking
  expect "d" "refused caller_reference" (← answerOf refused)
  check "after its refusal" !(← refused.cancel)
  -- While the owner makes it.
  let (reached, on) ← stopped rig.begins
  let (made, go) ← sendSlowly engine (.ok (small "e"))
  let _ ← IO.wait reached
  check "not taken on" (← made.cancel)
  on
  go
  expect "e" "cancelled" (← answerOf made)
  -- At any moment of its analysis: what `cancel` says is what happens.
  let mut won := 0
  for n in [0:120] do
    let ticket ← send engine (request s!"n{n}" (large 20000))
    IO.sleep (UInt32.ofNat (n % 12))
    let cancelled ← ticket.cancel
    if cancelled then won := won + 1
    expect s!"n{n}, cancel {cancelled}" (if cancelled then "cancelled" else "created")
      (← answerOf ticket)
  let tags := (orderOf (← rootOf engine).state).map (·.2)
  check s!"{won} cancelled, {tags.length} there" (tags.length == 2 + 120 - won)
  ended engine

private def inbox (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let wide := settings rig { limits with queueCommands := 2048, batchCommands := 1025 }
  match ← Engine.init wide storeId founder rig.outside with
  | .ok _ => throw (IO.userError "a batch that no drain can settle")
  | .error error => check "a batch that no drain can settle" (textAt error "tag" == "invalid")
  let narrow := { settings rig with inboxEntries := 3, inboxBytes := 100000 }
  let engine ← told "init" (← Engine.init narrow storeId founder rig.outside)
  let (reached, go) ← rig.hold writes
  let first ← send engine (small "a")
  let _ ← IO.wait reached
  let full (submission : Submission) : IO Unit := do
    match ← engine.submit submission.sources submission.command with
    | .ok _ => throw (IO.userError "taken into a full inbox")
    | .error error => check "its name" (error == .busy "inbox")
  full (request "large" (String.ofList (List.replicate 100000 'x')))
  let tickets ← ["b", "c", "d"].mapM fun tag => send engine (small tag)
  full (small "e")
  let some last := tickets.getLast? | throw (IO.userError "no ticket")
  check "cancelled" (← last.cancel)
  full (small "f")
  check "three entries" ((← engine.health).waiting == 3)
  go
  expect "a" "created" (← answerOf first)
  for ticket in tickets.dropLast do expect "b | c" "created" (← answerOf ticket)
  expect "room again" "created" (← ask engine (small "g"))
  check "an empty inbox" ((← engine.health).waiting == 0)
  let last := small "h"
  let whole ← must "in" (← engine.submitAlone narrow.inboxBytes fun _ =>
    .ok (last.sources, last.command))
  expect "all the room" "created" (← answerOf whole)
  ended engine
  -- What the owner makes has its place in the inbox from the start until its run is over.
  let rig ← Rig.new root (first := 2 ^ 64)
  let engine ← told "open" (← Engine.open' { settings rig with inboxEntries := 1 } rig.outside)
  let (reached, on) ← stopped rig.begins
  let (made, go) ← sendSlowly engine (.ok (small "i"))
  let _ ← IO.wait reached
  let second ← engine.submit (small "j").sources (small "j").command
  check "one entry" ((← engine.health).waiting == 1)
  on
  go
  expect "i" "created" (← answerOf made)
  refusal "the second" (.busy "inbox") second
  let (reached, go) ← rig.hold writes
  let runs ← must "in" (← engine.submitAlone 65536 fun _ =>
    .ok ((small "l").sources, (small "l").command))
  let _ ← IO.wait reached
  check "it runs" ((← engine.health).waiting == 1)
  go
  expect "l" "created" (← answerOf runs)
  check "its run is over" ((← engine.health).waiting == 0)
  ended engine
  -- An answer that is out ends its entry's wait. No sleep between the two: the moment is short.
  let rig ← Rig.new root (first := 2 ^ 65)
  let engine ← told "open" (← Engine.open' (settings rig) rig.outside)
  let nameless : Submission := { small "k" with command := .object [] }
  for turn in [0:4000] do
    let ticket ← if turn % 2 = 0 then send engine nameless
      else must "in" (← engine.submitAlone 4096 fun _ => .error (.str "no"))
    while !(← IO.hasFinished ticket.answer) do pure ()
    check "an answered entry" ((← engine.health).waiting == 0)
  ended engine
  -- The store's own queue has room for less than a turn.
  let rig ← Rig.new root (first := 2 ^ 65)
  let reply := 2 * DevReply.reservation (small "k").command
  let engine ← opened rig { limits with queueReplyBytes := reply, replyBytes := reply }
  let (reached, go) ← rig.hold writes
  let first ← send engine (small "k")
  let _ ← IO.wait reached
  let tickets ← ["l", "m", "n", "o"].mapM fun tag => send engine (small tag)
  go
  let answers ← (first :: tickets).mapM answerOf
  let told := answers.map fun answer => match answer with
    | .refused error => textAt error "resource"
    | answer => tagOf answer
  check s!"{told}" (told ==
    ["created", "created", "created", "queue_reply_bytes", "queue_reply_bytes"])
  ended engine

/-- Call `index` of the run that takes two tickets fails. False: the run has no such call. -/
private def failing (index code : Nat) (root : Files.RootPath) : IO Bool := do
  let rig ← Rig.new root
  let limits := { limits with batchCommands := 2 }
  let engine ← begun rig limits
  let _ ← ask engine (small "a")
  let _ ← ask engine (small "b")
  let page ← must "page" (← engine.page (query "rows" (limit := 1)))
  let (reached, go) ← rig.hold writes
  let before ← send engine (small "c")
  let _ ← IO.wait reached
  let tickets ← ["d", "e", "f"].mapM fun tag => send engine (small tag)
  let (run, _) ← rig.at_.get
  let struck ← IO.mkRef false
  let (slow, free) ← slowly engine (·.root.state.revisions.length)
  rig.kernel.set fun now at_ call => do
    if now ≠ run + 1 || at_ ≠ index then return none
    if let .random _ := call then return none
    struck.set true
    return some (.errno code)
  go
  expect "c" "created" (← answerOf before)
  let answers ← tickets.mapM answerOf
  let [d, e, f] := answers | throw (IO.userError "three answers")
  let health ← engine.health
  let status := textAt (field (match d with | .settled outcome _ => outcome | _ => .null) "error")
    "status"
  let at_ := s!"call {index}, errno {code}"
  if tagOf d == "created" then
    -- Not a call that fails: none of this run's, or one whose failure costs nothing.
    check s!"{at_}: a whole run" (tagOf e == "created" && tagOf f == "created" && !health.poisoned)
  else
    expect at_ s!"error stopped {status}" d
    expect at_ s!"error stopped {status}" e
    expect at_ "refused busy poisoned" f
    check at_ (health.poisoned && health.generation == 3)
    refusal at_ .unavailable (← engine.withView fun pin => pin.id)
    refusal at_ .unavailable (← engine.page (query "rows"))
    refusal at_ .unavailable (← engine.page (query "changes" (.object [("since", .int 0)])))
    let rest ← must at_ (← engine.continuePage (textAt page "next_cursor") (query "rows"))
    check s!"{at_}: a cursor from before" ((arrayAt rest "items").length == 1)
    let later := small "g"
    refusal at_ (.busy "poisoned") (← engine.submit later.sources later.command)
  free
  check s!"{at_}: a view from before" ((← IO.ofExcept (← IO.wait slow)) == 2)
  rig.kernel.set fun _ _ _ => return none
  let _ ← engine.close
  let again ← Rig.new root (first := 2 ^ 64)
  let engine ← opened again limits
  let generation := (← engine.health).generation
  if tagOf d == "created" then check s!"{at_}: reopened" (generation == 5)
  else if status == "known_not_committed" then
    check s!"{at_}: {status}, reopened at {generation}" (generation == 3)
  else check s!"{at_}: {status}, reopened at {generation}" ([3, 4].contains generation)
  expect at_ "created" (← ask engine (small "h"))
  ended engine
  return ← struck.get

private def poison (root : Files.RootPath) : IO Unit := do
  for code in [5, 28] do
    let mut index := 0
    while ← failing index code { root with name := s!"{root.name}-{code}-{index}" } do
      index := index + 1
    check "a run makes calls" (20 < index)
    IO.println s!"    errno {code} at each of {index} calls"

private def closing (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig
  let _ ← ask engine (small "a")
  let _ ← ask engine (small "b")
  let page ← must "page" (← engine.page (query "rows" (limit := 1)))
  let (reached, go) ← rig.hold writes
  let taken ← send engine (small "c")
  let _ ← IO.wait reached
  let waiting ← send engine (small "d")
  let (slow, free) ← slowly engine (·.root.state.revisions.length)
  let close ← IO.asTask (prio := .dedicated) engine.close
  while !(← engine.health).closing do IO.sleep 1
  match ← engine.submit [] nothing.command with
  | .ok _ => throw (IO.userError "submitted after close")
  | .error error => check "its name" (error == .closed)
  refusal "a view" .closed (← engine.withView fun pin => pin.id)
  refusal "a page" .closed (← engine.page (query "rows"))
  refusal "a cursor" .closed
    (← engine.continuePage (textAt page "next_cursor") (query "rows"))
  go
  expect "taken on before" "created" (← answerOf taken)
  expect "not looked at" "refused closed" (← answerOf waiting)
  IO.sleep 100
  check "a reader is inside" !(← IO.hasFinished close)
  free
  check "its root" ((← IO.ofExcept (← IO.wait slow)) == 2)
  check "closed" (← IO.ofExcept (← IO.wait close)).isNone
  check "again" (← engine.close).isNone
  let rig ← Rig.new root (first := 2 ^ 64)
  let engine ← opened rig
  check "what was answered" ((← engine.health).generation == 3)
  -- Before the owner has taken an entry on, close refuses it.
  let (reached, on) ← stopped rig.begins
  let (made, go) ← sendSlowly engine (.ok (small "e"))
  let _ ← IO.wait reached
  let behind ← send engine (small "f")
  let close ← IO.asTask (prio := .dedicated) engine.close
  while !(← engine.health).closing do IO.sleep 1
  on
  go
  expect "in its making" "refused closed" (← answerOf made)
  expect "behind it" "refused closed" (← answerOf behind)
  check "closed" (← IO.ofExcept (← IO.wait close)).isNone
  let rig ← Rig.new root (first := 2 ^ 65)
  let engine ← opened rig
  check "nothing of them" ((← engine.health).generation == 3)
  rig.kernel.set fun _ _ call => return match call with
    | .close _ => some (.errno 5)
    | _ => none
  let some first ← engine.close | throw (IO.userError "a close that fails says nothing")
  IO.println s!"    a close that fails: {shown first}"
  check "to everybody" ((← engine.close) == some first)

/-- Nobody finds the store closed in one place + open in the other. -/
private def oneStep (root : Files.RootPath) : IO Unit := do
  for n in [0:80] do
    let engine ← begun (← Rig.new { root with name := s!"{root.name}-{n}" })
    let isClosed {α : Type} : Except RuntimeError α → Bool
      | .error error => error == .closed
      | .ok _ => false
    let submits : IO Bool := return isClosed (← engine.submit [] nothing.command)
    let reads : IO Bool := return isClosed (← engine.withView fun pin => pin.id)
    let callers ← [(submits, reads), (reads, submits)].mapM fun (first, second) =>
      IO.asTask (prio := .dedicated) do
        while !(← first) do pure ()
        second
    IO.sleep 1
    check "closed" (← engine.close).isNone
    check "after it" ((← reads) && (← submits))
    for caller in callers do
      check s!"round {n}: closed here, open there" (← IO.ofExcept (← IO.wait caller))

/-- What a run leaves behind keeps what it brought. -/
private def leftover (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  -- Room for any one of the long requests below (≈ 18 MB certified), not for all of them (≈ 30 MB).
  let engine ← begun rig { limits with batchRetainedBytes := 23068672 }
  let (reached, go) ← rig.hold writes
  let held ← send engine (small "a")
  let _ ← IO.wait reached
  -- Each with a text of its own: one that a run has written would serve them all.
  let tickets ← (List.range 60).mapM fun n =>
    send engine (request s!"l{n}" (large (60000 + n)))
  go
  expect "a" "created" (← answerOf held)
  for ticket in tickets do expect "l" "created" (← answerOf ticket)
  let runs := (← engine.health).generation
  check s!"{runs} runs" (2 < runs)
  ended engine

/-- A failure takes along what was taken on + has not run. -/
private def suffix (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  -- Room for any one of the long requests below (≈ 18 MB certified), not for all of them (≈ 30 MB).
  let engine ← begun rig { limits with batchRetainedBytes := 23068672 }
  let (reached, go) ← rig.hold writes
  let held ← send engine (small "a")
  let _ ← IO.wait reached
  let (run, _) ← rig.at_.get
  let tickets ← (List.range 60).mapM fun n => send engine (request s!"l{n}" (large 60000))
  let behind ← send engine (small "b")
  rig.kernel.set fun now _ call => return match call with
    | .write .. => if now = run + 1 then some (.errno 5) else none
    | _ => none
  go
  expect "a" "created" (← answerOf held)
  let answers ← (tickets ++ [behind]).mapM answerOf
  let ran := (answers.takeWhile fun answer => (tagOf answer) == "error stopped").length
  check s!"{ran} of {answers.length} ran" (0 < ran && ran < tickets.length)
  for answer in answers.drop ran do expect "it had not run" "error unavailable" answer
  let health ← engine.health
  check "poisoned" (health.poisoned && health.generation == 1 && health.waiting == 0)
  let _ ← engine.close
  let engine ← opened (← Rig.new root (first := 2 ^ 64))
  expect "again" "created" (← ask engine (small "c"))
  ended engine

/-- No candidate is asked for while `act` runs. -/
private def Rig.undrawn (rig : Rig) (act : IO Unit) : IO Unit := do
  let usual ← rig.handles.get
  let asked ← IO.mkRef false
  rig.handles.set do asked.set true; usual
  act
  check "no candidate was drawn" !(← asked.get)
  rig.handles.set usual

private def cursors (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let limits := { limits with cursorHandles := 3 }
  let engine ← begun rig limits
  for tag in ["a", "b", "c"] do let _ ← ask engine (small tag)
  let one := query "rows" (limit := 1)
  -- A draw that blocks holds its own reader alone.
  let usual ← rig.handles.get
  let (reached, go) ← stopped rig.handles
  let slow ← IO.asTask (prio := .dedicated) (engine.page one)
  let _ ← IO.wait reached
  expect "a commit" "created" (← ask engine (small "d"))
  check "a view" ((← rootOf engine).state.generation == 4)
  let whole ← must "a whole page" (← engine.page (query "rows"))
  check "of the newest root" ((arrayAt whole "items").length == 4)
  go
  let page ← must "the slow one" (← IO.ofExcept (← IO.wait slow))
  check "of its own root" (numberAt page "total" == 3)
  let known := textAt page "next_cursor"
  -- Seven candidates that are taken, then eight.
  let again (times : Nat) : IO Unit := do
    let left ← IO.mkRef times
    rig.handles.set do
      if (← left.modifyGet fun n => (n, n - 1)) = 0 then usual
      else return some (.bytes (handle 0))
  check "the first candidate" (known == Fvapi.Hash.hex (handle 0))
  again 7
  let _ ← must "the eighth" (← engine.page one)
  again 8
  refusal "none left" (.semantic .collisionExhausted) (← engine.page one)
  let failures : List (IO (Option Files.Reply)) := [return none, return some (.errno 5),
    return some (.bytes (wide 1 15)), throw (IO.userError "no candidate")]
  for failure in failures do
    rig.handles.set failure
    refusal "no entropy" (.semantic .entropyUnavailable) (← engine.page one)
  rig.handles.set usual
  let _ ← must "nothing left behind" (← engine.page one)
  rig.undrawn do refusal "no room" (.busy "cursor_handles") (← engine.page one)
  let health ← engine.health
  check "what is there" (health.cursors == 3 && health.readers == 0)
  rig.monotonic.set limits.cursorLifetime
  let page ← must "room again" (← engine.page one)
  check "the expired are gone" ((← engine.health).cursors == 1)
  -- Close waits for the readers that wait for their candidates, their pages come too late.
  let (_, go) ← stopped rig.handles
  let slow ← IO.asTask (prio := .dedicated) (engine.page one)
  let next ← IO.asTask (prio := .dedicated) (engine.continuePage (textAt page "next_cursor") one)
  while (← engine.health).readers < 2 do IO.sleep 1
  let close ← IO.asTask (prio := .dedicated) engine.close
  while !(← engine.health).closing do IO.sleep 1
  IO.sleep 100
  check "a reader is inside" !(← IO.hasFinished close)
  go
  refusal "too late" .closed (← IO.ofExcept (← IO.wait slow))
  refusal "its successor" .closed (← IO.ofExcept (← IO.wait next))
  check "closed" (← IO.ofExcept (← IO.wait close)).isNone

/-- A cursor's sixteen bytes come in as many calls as the machine takes for them (S16): each asks
for what is missing, a signal ends at most 64 in a row, no byte or another error ends the draw. -/
private def draws (_ : Files.RootPath) : IO Unit := do
  let whole := wide 0x000102030405060708090a0b0c0d0e0f 16
  let part (start stop : Nat) : Option Files.Reply := some (.bytes (whole.extract start stop))
  let signals (count : Nat) : List (Option Files.Reply) := .replicate count (some (.errno 4))
  let wants (what : String) (replies : List (Option Files.Reply)) (all : Bool)
      (counts : List Nat) : IO Unit := do
    let left ← IO.mkRef replies
    let asked ← IO.mkRef ([] : List Nat)
    let got ← Draw.all fun count => do
      asked.modify (count :: ·)
      left.modifyGet fun left => (left.head?.getD none, left.tail)
    check s!"draw, {what}: other bytes" (got.map (·.data) == if all then some whole.data else none)
    check s!"draw, {what}: other calls" ((← asked.get).reverse == counts)
    check s!"draw, {what}: a call too few" (← left.get).isEmpty
  wants "at once" [part 0 16] true [16]
  wants "two parts" [part 0 5, part 5 16] true [16, 11]
  wants "byte by byte" ((List.range 16).map fun at_ => part at_ (at_ + 1)) true
    ((List.range 16).map (16 - ·))
  wants "64 signals" (signals 64 ++ [part 0 16]) true (.replicate 65 16)
  wants "65 signals" (signals 65) false (.replicate 65 16)
  wants "64 more behind a part" (signals 64 ++ [part 0 1] ++ signals 64 ++ [part 1 16]) true
    (.replicate 65 16 ++ .replicate 65 15)
  wants "65 behind a part" ([part 0 1] ++ signals 65) false (16 :: .replicate 65 15)
  wants "no byte" [part 0 0] false [16]
  wants "no more" [part 0 3, part 3 3] false [16, 13]
  wants "another error" [some (.errno 5)] false [16]
  wants "a broken boundary" [none] false [16]
  let system ← Engine.Outside.system
  let own : IO ByteArray := do
    let some (.bytes bytes) ← system.random | throw (IO.userError "the machine has none")
    return bytes
  let (one, two) := (← own, ← own)
  check "sixteen bytes, never the same" (one.size = 16 && two.size = 16 && one.data != two.data)

/-- A page + the cursor that it brings are one step at one time. -/
private def handover (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig { limits with cursorHandles := 2 }
  for tag in ["a", "b", "c"] do let _ ← ask engine (small tag)
  let one := query "rows" (limit := 1)
  let life := limits.cursorLifetime
  -- `first` = a reader's time until it has asked `count` times, then `first + 1`.
  let passes (first count : Nat) : IO Unit := do
    rig.monotonic.set first
    let asked ← IO.mkRef 0
    rig.asks.set do
      if (← asked.modifyGet fun n => (n, n + 1)) = count then rig.monotonic.set (first + 1)
  let mut start := 0
  for count in [1, 2] do
    let page ← must "a page" (← engine.page one)
    passes (start + life - 1) count
    refusal s!"it ran out after {count}" (.semantic .invalid)
      (← engine.continuePage (textAt page "next_cursor") one)
    check "nobody's place is taken" ((← engine.health).cursors == 0)
    start := start + life
  let page ← must "a page" (← engine.page one)
  passes (start + life - 1) 1
  let _ ← must "a last page needs no place"
    (← engine.continuePage (textAt page "next_cursor") (query "rows"))
  -- Two for the last place: the second is told so, whatever it has drawn.
  let _ ← must "the first place" (← engine.page one)
  let usual ← rig.handles.get
  let (reached, go) ← stopped rig.handles
  let slow ← IO.asTask (prio := .dedicated) (engine.page one)
  let _ ← IO.wait reached
  rig.handles.set usual
  let _ ← must "the quick one" (← engine.page one)
  go
  refusal "the slow one" (.busy "cursor_handles") (← IO.ofExcept (← IO.wait slow))
  let health ← engine.health
  check "both places, no reader" (health.cursors == 2 && health.readers == 0)
  ended engine
  let rig ← Rig.new root (first := 2 ^ 64)
  let engine ← opened rig { limits with cursorBytes := 512 }
  rig.undrawn do
    refusal "no room" (.busy "cursor_bytes") (← engine.page one)
    refusal "whose rows" (.semantic .invalid)
      (← engine.page one (owner := some ⟨sha256 .empty, 0⟩))
  ended engine
  -- Of the candidates a reader has drawn the first free one stands, though it was not when drawn.
  let rig ← Rig.new root (first := 2 ^ 65)
  let engine ← opened rig { limits with cursorHandles := 3 }
  let _ ← must "a cursor" (← engine.page one)
  rig.monotonic.set 1
  let page ← must "a later one" (← engine.page one)
  let usual ← rig.handles.get
  let tries ← IO.mkRef 0
  rig.handles.set do
    let n ← tries.modifyGet fun n => (n, n + 1)
    if n = 1 then rig.monotonic.set life
    return some (.bytes (handle (min n 1)))
  let free ← must "its holder has expired" (← engine.page one)
  check "the first of two" (textAt free "next_cursor" == Fvapi.Hash.hex (handle 0) &&
    (← tries.get) == 2)
  -- What a reader continues has run out meanwhile, its handle drawn again for another collection.
  let (reached, go) ← stopped rig.handles
  let slow ← IO.asTask (prio := .dedicated) (engine.continuePage (textAt page "next_cursor") one)
  let _ ← IO.wait reached
  rig.monotonic.set (2 * life)
  rig.handles.set (return some (.bytes (handle 1)))
  let other ← must "its handle again" (← engine.page one)
  check "the same handle" (textAt other "next_cursor" == textAt page "next_cursor")
  rig.handles.set usual
  go
  refusal "it stands for another page" (.semantic .invalid) (← IO.ofExcept (← IO.wait slow))
  check "the other one alone" ((← engine.health).cursors == 1)
  let page := other
  -- A last page stands where it began: one question for the time.
  let asked ← IO.mkRef 0
  rig.asks.set (asked.modify (· + 1))
  let _ ← must "a last page" (← engine.continuePage (textAt page "next_cursor") (query "rows"))
  check "one step" ((← asked.get) == 1)
  -- A hold's time is taken under the lock: whoever has the lock later has no earlier one.
  for count in [0, 1] do
    rig.asks.set (return)
    let (reached, go) ← stopped rig.asks
    let stops ← rig.asks.get
    let asked ← IO.mkRef 0
    rig.asks.set do if (← asked.modifyGet fun n => (n, n + 1)) = count then stops
    let first ← IO.asTask (prio := .dedicated) (engine.page one)
    let _ ← IO.wait reached
    let second ← IO.asTask (prio := .dedicated) engine.health
    IO.sleep 100
    check s!"question {count} under the lock" !(← IO.hasFinished second)
    go
    let _ ← must "a page" (← IO.ofExcept (← IO.wait first))
    let _ ← IO.ofExcept (← IO.wait second)
  rig.asks.set (return)
  ended engine

private def views (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig
  let _ ← ask engine (small "a")
  let charge ← view engine fun pin => pin.bytes
  ended engine
  let engine ← opened (← Rig.new root (first := 2 ^ 64))
    { limits with pinnedBytes := charge + charge / 2 }
  let (slow, free) ← slowly engine (·.bytes)
  refusal "two at once" (.busy "pinned_bytes") (← engine.withView fun pin => pin.id)
  refusal "a page beside it" (.busy "pinned_bytes") (← engine.page (query "rows"))
  free
  check "its charge" ((← IO.ofExcept (← IO.wait slow)) == charge)
  for _ in [0:100] do
    let _ ← view engine fun pin => pin.id
    let _ ← must "a page" (← engine.page (query "rows"))
    refusal "a page that is none" (.semantic .invalid) (← engine.page (query "rows" (limit := 0)))
  ended engine

/-- A source is its submission's alone. -/
private def sources (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let limits := { limits with batchCommands := 8 }
  let engine ← begun rig limits
  expect "the key" "created" (← ask engine (small "a" (some "key")))
  -- Refused with everything it brought.
  let wrong := small "b"
  let broken := { wrong with command := .object [("type", .str "request")] }
  expect "not a command" "refused invalid" (← ask engine broken)
  expect "its source is gone" "refused caller_reference" (← ask engine wrong.lacking)
  -- Settled without an effect: its sources are nobody's.
  let mismatch := small "c" (some "key")
  expect "another intent" "error idempotency_mismatch" (← ask engine mismatch)
  expect "nor this one's" "refused caller_reference"
    (← ask engine { mismatch.lacking with tag := "d" })
  -- What the next root drops, or another kind of object, is nobody's to name.
  let reference := (← rootOf engine).reference
  let digest := reference.digest
  expect "a generation" "refused caller_reference" (← ask engine
    ((small "g").naming (refValue ⟨.requestContent, digest, reference.bytes⟩)))
  let .bytes generation := (← rootOf engine).data.observe
    (objectKey (.record ⟨.generation, digest, reference.bytes⟩)) |
    throw (IO.userError "no generation")
  expect "its directories" "refused caller_reference" (← ask engine
    { small "g" with sources := .record .generation generation :: (small "g").sources })
  -- One turn: the second leans on what the first brings.
  let (reached, go) ← rig.hold writes
  let held ← send engine (small "e")
  let _ ← IO.wait reached
  let brings ← send engine (small "f")
  let leans ← send engine (small "f").lacking
  go
  let _ ← answerOf held
  expect "brings" "created" (← answerOf brings)
  expect "leans" "refused caller_reference" (← answerOf leans)
  -- An update may name the audit that it writes itself, as this record alone: under another kind or
  -- length it would read what another ticket brought.
  let lookup := miss "v" "spec.v" (← rootOf engine).state
  let .settled row _ ← ask engine lookup | throw (IO.userError "v")
  let update := resolve "u" (textAt (rowOf row) "id") 1
  let audit := update.audit
  let named (kind : Kind) (bytes : Nat) : Value := refValue ⟨kind, sha256 audit, bytes⟩
  let resolved (bytes : Nat) := ("resolved", Value.object
    [("statement", .str "example : True := trivial"), ("request", named .requestRecord bytes)])
  let (reached, go) ← rig.hold writes
  let held ← send engine (small "i")
  let _ ← IO.wait reached
  let brings ← send engine { nothing with
    sources := update.sources ++ [.record .requestRecord audit] }
  let kind ← send engine
    (update.also [resolved audit.size, ("attempt", named .rowAttempt audit.size)])
  let length ← send engine (update.also [resolved (audit.size + 1)])
  let own ← send engine (update.also [resolved audit.size])
  go
  let _ ← answerOf held
  expect "brings an audit" "noop" (← answerOf brings)
  expect "another kind" "refused caller_reference" (← answerOf kind)
  expect "another length" "refused caller_reference" (← answerOf length)
  expect "its own" "updated" (← answerOf own)
  -- Many with one large source, more than a run takes: those that ran leave it to the rest.
  let (reached, go) ← rig.hold writes
  let held ← send engine (small "h")
  let _ ← IO.wait reached
  let (run, _) ← rig.at_.get
  let tickets ← (List.range 24).mapM fun n =>
    send engine (request s!"l{n}" (large 60000) (some "key"))
  go
  let _ ← answerOf held
  for ticket in tickets do
    expect "one of many" "error idempotency_mismatch" (← answerOf ticket)
  check s!"{(← rig.at_.get).1 - run} runs" (run + 2 ≤ (← rig.at_.get).1)
  ended engine

/-- An entry, then what it answers, one after another. -/
private def library (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig
  for provision in provisions do expect "a descriptor" "provisioned" (← ask engine provision)
  let shelve (tag id : String) (revision count : Nat) : IO Shelved := do
    expect tag "admitted" (← answerOf (← sendAlone engine fun now generation =>
      (admit tag id revision count now generation).1))
    return (admit tag id revision count 0 0).2
  let old ← shelve "a" "entry.a" 1 2
  let new ← shelve "b" "entry.a" 2 256
  let state : IO State := return (← rootOf engine).state
  let found := hit "c" (← state) old
  expect "a hit" "answer" (← ask engine found)
  expect "by its artifact" "answer" (← ask engine
    (hit "d" (← state) new (.object [("artifact_sha256", .str new.artifact)])))
  expect "a check" "answer" (← ask engine (checked "e" (← state) new "input".toUTF8))
  expect "of as much as a body may hold" "answer"
    (← ask engine (checked "f" (← state) new ⟨Array.replicate 65536 7⟩ false))
  expect "its bundle once more" "issued" (← ask engine (issue found old 1))
  expect "the same receipt" "error duplicate" (← ask engine (issue found old 1))
  let .settled row _ ← ask engine (miss "g" "spec.g" (← state)) | throw (IO.userError "g")
  let row := textAt (rowOf row) "id"
  let claim : Attempt := ⟨1, 1, 1, .active, 0, 10, none⟩
  expect "a claim" "updated" (← ask engine (attempt "h" row 1 claim))
  expect "given up" "updated" (← ask engine (attempt "i" row 2
    { claim with version := 2, event := 2, state := .released, ended := some 5 }))
  ended engine

/-- What was refused, cancelled, settled or read leaves nothing in memory: every submission brings a
megabyte that nothing names. -/
private def leaks (root : Files.RootPath) : IO Unit := do
  let engine ← begun (← Rig.new root)
  expect "the key" "created" (← ask engine (small "a" (some "key")))
  let megabyte : ByteArray := ⟨Array.replicate 1048576 0⟩
  let heavy (n : Nat) (submission : Submission) : Submission :=
    let own := (megabyte.set! 0 (UInt8.ofNat n)).set! 1 (UInt8.ofNat (n / 256))
    { submission with sources := .blob own :: submission.sources }
  let round (number : Nat) : IO Unit := do
    for step in [0:48] do
      let n := 48 * number + step
      let tag := s!"n{n}"
      expect tag "created" (← ask engine (heavy n (small tag)))
      expect tag "error idempotency_mismatch" (← ask engine (heavy n (small tag (some "key"))))
      let lacking := heavy n { small s!"{tag}.x" with sources := [] }
      expect tag "refused caller_reference" (← ask engine lacking)
      expect tag "refused caller_reference" (← answerOf (← must "in" (← engine.submitAlone
        2000000 fun _ => .ok (lacking.sources, lacking.command))))
      let ticket ← send engine (heavy n (small s!"{tag}.y" (some "key")))
      let _ ← ticket.cancel
      let _ ← answerOf ticket
      let _ ← view engine fun pin => pin.id
  round 0
  let before ← memory "VmRSS"
  for number in [1:5] do round number
  let after ← memory "VmRSS"
  let grown := (after - before) / 1048576
  IO.println s!"    {grown} MiB more after {4 * 48 * 5} megabytes"
  check s!"{grown} MiB stay" (grown < 48)
  ended engine

/-- Refusals do not keep a waiting ticket from its run. -/
private def turns (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig { limits with batchCommands := 4 }
  let (reached, go) ← rig.hold writes
  let held ← send engine (small "a")
  let _ ← IO.wait reached
  let taken ← send engine (small "b")
  let refused ← (List.range 20).mapM fun n =>
    send engine (small s!"r{n}").lacking
  let ahead ← IO.mkRef none
  rig.begins.set do
    if (← ahead.get).isNone then
      ahead.set (some (← refused.filterM fun ticket => IO.hasFinished ticket.answer).length)
  go
  let _ ← answerOf held
  expect "b" "created" (← answerOf taken)
  let some ahead ← ahead.get | throw (IO.userError "no run")
  check s!"{ahead} refusals looked at before its run" (ahead ≤ 3)
  for ticket in refused do expect "r" "refused caller_reference" (← answerOf ticket)
  ended engine

/-- Limits for two tickets carry any number of them, one after the other. -/
private def completions (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let reply := 2 * DevReply.reservation (small "a").command
  let engine ← begun rig { limits with
    queueCommands := 2, batchCommands := 2, queueReplyBytes := reply, replyBytes := reply }
  for n in [0:40] do
    expect "one more" "created" (← ask engine (small s!"n{n}"))
  ended engine

private def checkpointed (root : SealedRoot) : Bool :=
  (root.layout.views.get .rows).checkpoint.isSome

/-- A store opens under any tail limits; its next commit with an effect follows them. -/
private def tails (root : Files.RootPath) : IO Unit := do
  let engine ← begun (← Rig.new root)
  for n in [0:12] do
    let _ ← ask engine (small s!"n{n}")
  check "no checkpoint" !(checkpointed (← rootOf engine))
  ended engine
  let engine ← opened (← Rig.new root (first := 2 ^ 64)) { limits with tailOperations := 4 }
  let before ← rootOf engine
  check "as it was" (before.state.generation == 12 && !checkpointed before)
  expect "nothing" "noop" (← ask engine nothing)
  check "no effect" ((← rootOf engine).current == before.current)
  expect "a commit" "created" (← ask engine (small "a"))
  let after ← rootOf engine
  check "a checkpoint" (checkpointed after)
  check "nothing behind it" ((after.layout.views.get .rows).tailCount == 0)
  ended engine
  let engine ← opened (← Rig.new root (first := 2 ^ 65))
  check "and back" ((← rootOf engine).current == after.current)
  ended engine

/-- One store, one engine. -/
private def alone (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let refused (what tag : String) (outcome : Except Value Engine) : IO Unit := do
    match outcome with
    | .ok _ => throw (IO.userError s!"{what}: a second engine")
    | .error error => check s!"{what}: {shown error}" (textAt error "tag" == tag)
  match ← Engine.open' (settings rig) rig.outside with
  | .ok _ => throw (IO.userError "opened nothing")
  | .error _ => pure ()
  rig.kernel.set fun _ _ call => return match call with
    | .random _ => some (.errno 5)
    | _ => none
  refused "no candidate" "entropy_unavailable"
    (← Engine.init (settings rig) storeId founder rig.outside)
  let rig ← Rig.new root
  let short := settings rig { limits with queueCommands := limits.batchCommands - 1 }
  refused "a queue below a batch" "invalid" (← Engine.init short storeId founder rig.outside)
  let engine ← begun rig
  let other ← Rig.new root (first := 2 ^ 64)
  refused "open" "store_locked" (← Engine.open' (settings other) other.outside)
  refused "init" "exists" (← Engine.init (settings other) storeId founder other.outside)
  expect "untouched" "created" (← ask engine (small "a"))
  ended engine
  refused "a queue below a batch" "invalid" (← Engine.open' short rig.outside)
  ended (← opened (← Rig.new root (first := 2 ^ 65)))

/-- Entries that run alone, between others. -/
private def apart (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig
  let (reached, go) ← rig.hold writes
  let first ← send engine (small "a")
  let _ ← IO.wait reached
  let before ← ["b", "c"].mapM fun tag => send engine (small tag)
  let one ← sendAlone engine (timely "d")
  let two ← sendAlone engine (timely "e")
  let cancelled ← sendAlone engine (timely "f")
  let sentence : Value := .object [("tag", .str "invalid")]
  let erring ← must "in" (← engine.submitAlone 1000 fun _ => .error sentence)
  let small' := small "g"
  let charge := Engine.chargeOf small'.sources small'.command
  let over ← must "in" (← engine.submitAlone (charge - 1) fun _ =>
    .ok (small'.sources, small'.command))
  let exact ← must "in" (← engine.submitAlone charge fun _ => .ok (small'.sources, small'.command))
  let lacking ← sendAlone engine fun _ _ => (small "h").lacking
  let after ← send engine (small "i")
  check "still waiting" (← cancelled.cancel)
  go
  let _ ← answerOf first
  let generations ← before.mapM fun ticket => do generationOf "before" (← answerOf ticket)
  check s!"what came before, in one run: {generations}" (generations == [2, 2])
  let mut last := 2
  for (tag, ticket) in [("d", one), ("e", two)] do
    let answer ← answerOf ticket
    expect tag "created" answer
    let .settled outcome generation := answer | throw (IO.userError tag)
    check s!"{tag} in generation {generation}" (generation == last + 1)
    last := generation
    let row := rowOf outcome
    let root ← rootOf engine
    let some origin := root.state.origins.newest.find? (·.id == textAt row "id") |
      throw (IO.userError "no origin")
    check "one time" (origin.created == numberAt row "updated_ms")
  expect "f" "cancelled" (← answerOf cancelled)
  expect "its error" "refused invalid" (← answerOf erring)
  expect "more than it said" "refused busy inbox" (← answerOf over)
  expect "g" "created" (← answerOf exact)
  expect "h" "refused caller_reference" (← answerOf lacking)
  expect "i" "created" (← answerOf after)
  let tags := (orderOf (← rootOf engine).state).map (·.2)
  check s!"in turn: {tags}" (tags == ["a", "b", "c", "d", "e", "g", "i"])
  -- Nothing is made for a store that takes nothing on.
  let (reached, go) ← rig.hold writes
  let failing ← send engine (small "j")
  let _ ← IO.wait reached
  let ticket ← must "in" (← engine.submitAlone 1000 fun _ => .error sentence)
  rig.kernel.set fun _ _ call => return match call with
    | .write .. => some (.errno 5)
    | _ => none
  go
  check "the disk fails" ((tagOf (← answerOf failing)).startsWith "error stopped")
  expect "poisoned" "refused busy poisoned" (← answerOf ticket)
  refusal "later" (.busy "poisoned") (← engine.submitAlone 1000 fun _ => .error sentence)
  let _ ← engine.close

/-- The wall clock goes back: what is there stays older than what comes. -/
private def clocks (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig
  let created ← ["a", "b", "c"].mapM fun tag => do
    let .settled outcome _ ← ask engine (small tag) | throw (IO.userError tag)
    return textAt (rowOf outcome) "id"
  let [a, b, c] := created | throw (IO.userError "three rows")
  let before ← engine.now
  rig.wall.set fun _ => 1000
  check "it stands" ((← engine.now) == before)
  expect "a" "updated" (← ask engine (decline "a2" a 1))
  rig.wall.set fun _ => before + 7
  check "it goes on" ((← engine.now) == before + 7)
  expect "b" "updated" (← ask engine (decline "b2" b 1))
  ended engine
  let rig ← Rig.new root (first := 2 ^ 64)
  rig.wall.set fun _ => 1000
  let engine ← opened rig
  check "behind the root it opened" ((← engine.now) == before + 7)
  expect "c" "updated" (← ask engine (decline "c2" c 1))
  ended engine

/-- An answer no kernel gives ends the process, whoever waits. -/
private def broken (root : Files.RootPath) : IO Unit := do
  let output ← IO.Process.output {
    cmd := (← IO.appPath).toString, args := #["broken-kernel", s!"{root.parent}/{root.name}"] }
  check s!"rc {output.exitCode}: {output.stderr}"
    (output.exitCode == 70 && output.stderr.startsWith "store: broken ")

def brokenKernel (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← begun rig
  rig.kernel.set fun _ _ call => return match call with
    | .write _ bytes => some (.wrote (bytes.size + 1))
    | _ => none
  let _ ← ask engine (small "a")

def cases : List (String × (Files.RootPath → IO Unit)) := [
  ("one-caller", crowd 1 60), ("eight-callers", crowd 8 30), ("many-callers", crowd 64 10),
  ("small-batches", crowd 16 10 { limits with batchCommands := 3 }),
  ("pages", pages), ("held-commit", held), ("cancel", cancels), ("inbox", inbox),
  ("poison", poison), ("leftover", leftover), ("suffix", suffix), ("close", closing),
  ("one-step", oneStep),
  ("cursors", cursors), ("draws", draws), ("handover", handover), ("views", views),
  ("sources", sources), ("library", library), ("leaks", leaks), ("turns", turns),
  ("completions", completions), ("tails", tails),
  ("apart", apart), ("clock", clocks), ("one-engine", alone), ("broken", broken)]

/-! A session of the driver, recorded by `engine-kinds.py`. -/

/-- Sixteen bytes from their hex text. -/
private def candidateOf (hex : String) : ByteArray :=
  wide (hex.foldl (init := 0) fun n digit =>
    16 * n + (digit.toNat - if digit.isDigit then 48 else 87)) 16

/-- Its batches, one after the other, under the same clock + the same candidates: the same answers,
the same CURRENT. -/
def recorded (input : IO.FS.Stream) (root : Files.RootPath) : IO Unit := do
  let next : IO DevProtocol.Frame := do
    match ← DevProtocol.readFrame input with
    | .ok (some frame) => return frame
    | .ok none => throw (IO.userError "no end")
    | .error error => throw (IO.userError error)
  let config ← must "its configuration" (DevConfig.decode (← next).header)
  let begins := (← next).header
  let rig ← Rig.new root
  let tape ← IO.mkRef (config.instances.take 1 ++ config.ids)
  -- Before a run's first call on a file a candidate is an id, later a temporary name.
  rig.kernel.set fun _ index call => do
    let 0 := index | return none
    let .random _ := call | return none
    match ← tape.modifyGet fun tape => (tape.head?, tape.tail) with
    | some (.candidate candidate) => return some (.bytes (candidateOf candidate))
    | _ => return some (.errno 5)
  rig.wall.set fun _ => config.clock
  let engine ← told "init" (← Engine.init (settings rig config.limits)
    (textAt begins "store_id") (textAt begins "founder") rig.outside)
  let mut count := 0
  repeat
    let ⟨header, bodies⟩ ← next
    if textAt header "op" == "end" then
      check "another CURRENT"
        ((← rootOf engine).current == (bodies.head?.map (·.data)).getD .empty)
      break
    rig.wall.set fun _ => numberAt header "clock_ms"
    let submissions ← (arrayAt header "commands").mapM fun asked => do
      let sources ← (arrayAt asked "sources").mapM fun source => do
        let some body := bodies.find? (·.id == textAt source "id") | throw (IO.userError "no body")
        if !present source "kind" then return Session.Source.blob body.data
        let some kind := kindOfName (textAt source "kind") | throw (IO.userError "no such kind")
        return .record kind body.data
      return (⟨"", sources, field asked "command"⟩ : Submission)
    -- All of them wait before the owner looks at the first ⇒ one turn, one run.
    let (_, go) ← sendSlowly engine (.error .null)
    let tickets ← submissions.mapM (send engine)
    go
    for (ticket, asked) in tickets.zip (arrayAt header "commands") do
      count := count + 1
      let came := match ← answerOf ticket with
        | .settled outcome _ => outcome
        | .refused error => .object [("refused", error)]
        | .cancelled => .null
      let wanted := field asked "outcome"
      check s!"{count}, {textAt (field asked "command") "type"}: {shown came}, not {shown wanted}"
        (came == wanted)
  ended engine
  IO.println s!"engine-kinds commands={count} pass"

end tests.store.native.Engine

open tests.store.native.Engine in
def run (args : List String) : IO UInt32 := do
  if let ["broken-kernel", path] := args then
    let some root := Fvapi.Sys.Files.RootPath.ofString? path | return 2
    brokenKernel root
    return 0
  let memory := if ← System.FilePath.isDir "/dev/shm" then "/dev/shm" else "/tmp"
  let base := (← IO.getEnv "FVAPI_NATIVE_DIR").getD memory
  let directory := s!"{base}/fvapi-engine-{Fvapi.Hash.hex (← IO.getRandomBytes 8)}"
  IO.FS.createDirAll directory
  try
    match args with
    | ["recorded"] => recorded (← IO.getStdin) ⟨directory, "recorded"⟩; return 0
    | names =>
      let chosen := cases.filter fun (name, _) =>
        names.isEmpty || names.any fun part => (name.splitOn part).length ≠ 1
      let mut failed := 0
      for (name, case) in chosen do
        let start ← IO.monoMsNow
        let task ← IO.asTask (prio := .dedicated) (case ⟨directory, name⟩)
        while !(← IO.hasFinished task) do
          if 400000 < (← IO.monoMsNow) - start then
            IO.println s!"HUNG {name}"
            IO.FS.removeDirAll directory
            IO.Process.exit 3
          IO.sleep 5
        match task.get with
        | .ok () => IO.println s!"PASS {name} {(← IO.monoMsNow) - start} ms"
        | .error error =>
          failed := failed + 1
          IO.println s!"FAIL {name}: {error}"
        (← IO.getStdout).flush
      IO.println s!"engine cases={chosen.length} failed={failed}"
      return if failed = 0 && !chosen.isEmpty then 0 else 1
  finally IO.FS.removeDirAll directory

/-- An engine that a failed case left open keeps a thread: `main` would wait for it. -/
def main (args : List String) : IO Unit := do
  let rc ← try run args catch error => do
    IO.println s!"FAIL {error}"
    pure 1
  (← IO.getStdout).flush
  IO.Process.exit rc.toUInt8
