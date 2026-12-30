import tests.store.cost.Limits

/-! A store under the load of two years (contract `docs/contracts/U4C-load.md` § 1), on the running
system; `load.py` runs one process a step + reads the disk.
  fvapi-store-load stock DIR COUNT SEED      a new store with a library of COUNT entries
  fvapi-store-load grow DIR CALLERS CYCLES   on with the mix until CYCLES of it are on record
  fvapi-store-load read DIR                  what the store says
  fvapi-store-load limits DIR EVENTS         the service's limits over it (`Limits.lean`)
  fvapi-store-load WINDOW DIR SIZE           open | first | alone | together | steady | flood |
                                             pages | both | crowd
Each answer is checked against what was asked; what the answers told (`Ledger`) is what every
collection holds in the end. FVAPI_LOAD_TRIAL=1: few cursors that live for 3 s. -/
namespace tests.store.cost

open Fvapi.Json Fvapi.Sys Fvapi.Store tests.store.native tests.store.native.Engine

/-- What a caller asks for. -/
inductive Act where
  | hit | fresh | hot | checked | request | keyed | update | issue | failure | admit
  | provision | noop
  deriving Repr, DecidableEq, Inhabited

def Act.name (act : Act) : String := ((reprStr act).splitOn ".").getLast?.getD ""

/-- Of 256 operations: lookups that find, that find nothing, that ask again for what was not there;
checks, requests, the same request again; steps of a row, bundles once more, refusals on record, an
admission. -/
def shares : List (Act × Nat) := [(.hit, 80), (.fresh, 32), (.hot, 40), (.checked, 32),
  (.request, 24), (.keyed, 8), (.update, 12), (.issue, 23), (.failure, 4), (.admit, 1)]

/-- The `m`-th operation of the mix: its kind + its number among those of this kind in its cycle;
every cycle has an order of its own. -/
def slotOf (m : Nat) : Act × Nat :=
  go shares ((m % 256 * 97 + m / 256 * 31) % 256)
where
  go : List (Act × Nat) → Nat → Act × Nat
    | (act, count) :: rest, place =>
      if place < count then (act, place) else go rest (place - count)
    | [], place => (.hit, place)

/-! What it runs against. -/

structure Calls where
  files : Nat := 0
  bytes : Nat := 0
  /-- Of `bytes`, those of directory nodes. -/
  nodes : Nat := 0
  read : Nat := 0
  /-- Barriers on files that were written, on the directories that name them. -/
  synced : Nat := 0
  named : Nat := 0
  /-- Descriptors of files that it made. -/
  made : Std.HashSet Nat := {}

private def nodeHead : ByteArray :=
  "{\"format\":\"fvapi.store.v1\",\"kind\":\"history-node\"".toUTF8

private def counted (calls : IO.Ref Calls) (outside : Engine.Outside) : Engine.Outside :=
  { outside with perform := fun call => do
      let reply ← outside.perform call
      calls.modify fun all => match call, reply with
        | .createFile .., some (.opened file) =>
          { all with files := all.files + 1, made := all.made.insert file }
        | .openAt .., some (.opened file) => { all with made := all.made.erase file }
        | .write _ bytes, some (.wrote count) => { all with
            bytes := all.bytes + count
            nodes := all.nodes +
              if bytes.extract 0 nodeHead.size == nodeHead then count else 0 }
        | .read .., some (.bytes bytes) => { all with read := all.read + bytes.size }
        | .sync file, _ =>
          if all.made.contains file then { all with synced := all.synced + 1 }
          else { all with named := all.named + 1 }
        | _, _ => all
      return reply }

/-- A row that many ask for: the counts that the answers told lie side by side. -/
structure Hot where
  row : String
  low : Nat
  high : Nat
  times : Nat

/-- What the store held at first + what the answers told since. -/
structure Ledger where
  operations : Nat
  rows : Nat
  changes : Nat
  answers : Nat
  requests : Nat
  /-- Names in the catalog + all revisions of them. -/
  entries : Nat
  revisions : Nat
  /-- Asked again, since an admission had made the basis stale. -/
  again : Nat := 0
  kinds : Std.HashMap String Nat := {}
  hot : Std.HashMap String Hot := {}
  /-- The row of a key + how often it was made. -/
  keyed : Std.HashMap String (String × Nat) := {}

structure Load where
  engine : Engine
  calls : IO.Ref Calls
  /-- Of the store: its library's names begin with it. -/
  seed : String
  /-- Of this process: no two name anything alike. -/
  run : String
  /-- Operations on record before the mix began. -/
  stocked : Nat
  shelf : IO.Ref (Array Shelved)
  /-- The next operation. -/
  next : IO.Ref Nat
  ledger : IO.Ref Ledger

/-- What a caller remembers. -/
structure Caller where
  /-- Rows that it opened, with the steps that each has taken; the first goes on until it closes. -/
  rows : List (String × Nat) := []
  /-- An answer on record + its entry. -/
  found : Option (Submission × Shelved) := none

private def stateOf (engine : Engine) : IO State := view engine fun pin => pin.root.state

private def limitsNow : IO Limits := do
  if (← IO.getEnv "FVAPI_LOAD_TRIAL").isNone then return Engine.service
  return { Engine.service with cursorHandles := 256, cursorLifetime := 3000 }

private def settingsOf (root : Files.RootPath) : IO Engine.Settings :=
  return { Engine.Settings.service root with limits := ← limitsNow }

private def loaded (engine : Engine) (calls : IO.Ref Calls) (seed : Option String := none) :
    IO Load := do
  let state ← stateOf engine
  let entries := state.entries.newest.reverse
  let seed ← match seed, entries.head? with
    | some seed, _ => pure seed
    | none, some entry => pure (((textAt entry.payload "id").splitOn ".").headD "")
    | none, none => throw (IO.userError "a store without a library")
  let named := entries.filter fun entry => numberAt entry.payload "revision" = 1
  let stock := named.filter fun entry => (textAt entry.payload "id").startsWith s!"{seed}.stock."
  return {
    engine, calls, seed, run := s!"{seed}.{state.generation}"
    stocked := provisions.length + stock.length
    shelf := ← IO.mkRef (entries.map fun entry => Shelved.of entry.payload).toArray
    next := ← IO.mkRef state.counters.operation
    ledger := ← IO.mkRef {
      operations := state.counters.operation, rows := state.origins.length
      changes := state.revisions.length, answers := state.answers.length
      requests := state.audits.length, entries := named.length, revisions := entries.length } }

/-! One operation. Defects that the checks behind it must find (`planted`): `lost` an answer that
nobody got, `entry` a hit on another entry, `page` the second page of a walk, `item` a collection
that reads otherwise. -/

private def filled (n size : Nat) : ByteArray :=
  let head := s!"{n} ".toUTF8
  head ++ ⟨Array.replicate (size - head.size) 120⟩

private def statement (n size : Nat) : String :=
  s!"example : {n} = {n} := rfl -- ".pushn 'x' size

/-- What an answer of the kind `wanted` says. -/
private def said (what wanted : String) (answer : Engine.Answer) : IO Value := do
  expect what wanted answer
  let .settled outcome _ := answer | throw (IO.userError what)
  return field outcome "result"

private def recordIn (result : Value) (name : String) : Value := field (field result name) "payload"

/-- What rests on a library that has grown meanwhile is asked again. -/
private partial def asked (load : Load) (tag : String) (made : State → Submission)
    (tries : Nat := 0) : IO (Submission × Value) := do
  let submission := made (← stateOf load.engine)
  let answer ← ask load.engine submission
  if tagOf answer == "error stale_basis" && tries < 100 then
    load.ledger.modify fun all => { all with again := all.again + 1 }
    asked load tag made (tries + 1)
  else
    let result ← said tag "answer" answer
    load.ledger.modify fun all => { all with
      answers := all.answers + 1, requests := all.requests + 1 }
    return (submission, field (recordIn result "answer") "result" |> fun value =>
      .object [("result", value), ("row", recordIn result "row")])

private def admitted (load : Load) (tag id : String) (revision count : Nat)
    (name : String := "Synthetic") (code : Option Value := none) : IO Unit := do
  let ticket ← sendAlone load.engine fun now generation =>
    (admit tag id revision count now generation (name := name) (code := code)).1
  let entry := (admit tag id revision count 0 0).2
  let result ← said tag "admitted" (← answerOf ticket)
  check s!"{tag}: admitted {shown result}" (field result "entry" == entry.identity)
  load.ledger.modify fun all => { all with
    requests := all.requests + 1, revisions := all.revisions + 1
    entries := all.entries + if revision = 1 then 1 else 0 }
  load.shelf.modify (·.push entry)

/-- A miss: its row, in the payload that the answer brought. -/
private def missed (load : Load) (tag spec : String) : IO Value := do
  let (_, answer) ← asked load tag (miss tag spec)
  let (found, row) := (field answer "result", field answer "row")
  check s!"{tag}: missed {shown answer}" (textAt found "outcome" == "miss" &&
    textAt (field found "keys") "spec_id" == spec && 0 < numberAt row "count")
  load.ledger.modify fun all => { all with
    changes := all.changes + 1
    rows := all.rows + if numberAt row "revision" = 1 then 1 else 0 }
  return row

private def created (load : Load) (tag : String) (result : Value) : IO String := do
  let row := recordIn result "row"
  check s!"{tag}: created {shown row}" (numberAt row "revision" = 1 && numberAt row "count" = 1 &&
    textAt row "state" == "queued")
  load.ledger.modify fun all => { all with
    rows := all.rows + 1, changes := all.changes + 1, requests := all.requests + 1 }
  return textAt row "id"

/-- The next step of a row that the caller opened: it is taken on, given up, resolved, declined. -/
private def step (load : Load) (tag row : String) (revision : Nat) : IO Unit := do
  let claim : Attempt := ⟨1, 1, 1, .active, 0, 10, none⟩
  let (submission, wanted) := match revision with
    | 1 => (attempt tag row 1 claim, "being_proved")
    | 2 => (attempt tag row 2
        { claim with version := 2, event := 2, state := .released, ended := some 5 }, "queued")
    | 3 =>
      let update := resolve tag row 3
      let audit := update.audit
      (update.also [("resolved", .object [("statement", .str (statement revision 40)),
        ("request", refValue ⟨.requestRecord, sha256 audit, audit.size⟩)])], "queued")
    | _ => (decline tag row revision, "declined")
  let next := recordIn (← said tag "updated" (← ask load.engine submission)) "row"
  check s!"{tag}: updated {shown next}" (textAt next "id" == row &&
    numberAt next "revision" = revision + 1 && textAt next "state" == wanted)
  load.ledger.modify fun all => { all with
    changes := all.changes + 1, requests := all.requests + 1 }

/-- Operation `n`, the `own`-th of its kind in `cycle`; what it was in the end: a caller without a
row opens one, one without an answer asks for one. -/
private def act (load : Load) (caller : IO.Ref Caller) (n : Nat) (what : Act) (own cycle : Nat) :
    IO Act := do
  let tag := s!"{load.run}.{n}"
  let shelf ← load.shelf.get
  let entry := shelf[n * 40503 % 65536 * shelf.size / 65536]?.getD ⟨"", 0, [], "", .null⟩
  let what ← match what with
    | .update => pure (if (← caller.get).rows.isEmpty then .fresh else what)
    | .issue => pure (if (← caller.get).found.isNone then .hit else what)
    | _ => pure what
  match what with
  | .hit =>
    let (found, answer) ← asked load tag (hit tag · entry)
    let result := field answer "result"
    let wanted := if ← planted "entry" then { entry with revision := entry.revision + 1 } else entry
    check s!"{tag}: found {shown result}"
      (textAt result "outcome" == "hit" && field result "entry" == wanted.identity)
    caller.modify ({ · with found := some (found, entry) })
  | .fresh =>
    let row ← missed load tag s!"unknown.{tag}"
    check s!"{tag}: not a new row" (numberAt row "count" = 1)
    caller.modify fun caller => { caller with rows :=
      if caller.rows.length < 64 then caller.rows ++ [(textAt row "id", 1)] else caller.rows }
  | .hot =>
    let spec := s!"hot.{load.seed}.{cycle / 256}.{own % 16}"
    let row ← missed load tag spec
    let (id, count) := (textAt row "id", numberAt row "count")
    let same ← load.ledger.modifyGet fun all =>
      let seen := (all.hot[spec]?).getD ⟨id, count, count, 0⟩
      let next : Hot := ⟨id, min seen.low count, max seen.high count, seen.times + 1⟩
      (seen.row == id, { all with hot := all.hot.insert spec next })
    check s!"{tag}: another row for {spec}" same
  | .checked =>
    let size := if own % 32 = 31 then 65536 else if own % 8 = 7 then 8192 else 200
    let input := filled n size
    let (_, answer) ← asked load tag (checked tag · entry input)
    let result := field answer "result"
    check s!"{tag}: checked {shown result}" (field result "entry" == entry.identity &&
      field result "input" == blobOf input && textAt result "verdict" == "accept")
  | .request =>
    let size := if own % 24 = 23 then 60000 else if own % 8 = 7 then 4096 else 40
    let answer ← ask load.engine (request tag (statement n size))
    discard <| created load tag (← said tag "created" answer)
  | .keyed =>
    let key := s!"{load.run}.{cycle}"
    let answer ← ask load.engine (request tag (statement cycle 40) (some key))
    let made := tagOf answer == "created"
    let row ← if made then created load tag (← said tag "created" answer) else do
      load.ledger.modify fun all => { all with requests := all.requests + 1 }
      pure (textAt (recordIn (← said tag "replay" answer) "row") "id")
    let same ← load.ledger.modifyGet fun all =>
      let (first, times) := (all.keyed[key]?).getD (row, 0)
      (first == row,
        { all with keyed := all.keyed.insert key (first, times + if made then 1 else 0) })
    check s!"{tag}: another row for the key {key}" same
  | .update =>
    let some (row, revision) ← caller.modifyGet fun caller =>
      (caller.rows.head?, { caller with rows := caller.rows.tail }) | throw (IO.userError tag)
    step load tag row revision
    if revision < 4 then
      caller.modify fun caller => { caller with rows := (row, revision + 1) :: caller.rows }
  | .issue =>
    if let some (found, entry) := (← caller.get).found then
      let result ← said tag "issued" (← ask load.engine (issue found entry n))
      check s!"{tag}: no receipt" (present result "receipt")
  | .failure =>
    discard <| said tag "recorded_failure" (← ask load.engine (failure tag))
    load.ledger.modify fun all => { all with requests := all.requests + 1 }
  | .admit =>
    let (id, revision) := if cycle % 8 = 7 then
        (entry.id, 1 + shelf.foldl (init := 0) fun top other =>
          if other.id == entry.id then max top other.revision else top)
      else (s!"{load.seed}.more.{tag}", 1)
    admitted load tag id revision (if cycle % 50 = 0 then 32 else 2)
  | .provision =>
    discard <| said tag "provisioned" (← ask load.engine (provision s!"a challenge of {tag}"))
  | .noop => discard <| said tag "noop" (← ask load.engine nothing)
  load.ledger.modify fun all => { all with
    -- A command that asks for nothing leaves nothing on record.
    operations := all.operations + if what = .noop then 0 else 1
    kinds := all.kinds.insert what.name ((all.kinds[what.name]?).getD 0 + 1) }
  return what

private def Load.number (load : Load) : IO Nat := load.next.modifyGet fun n => (n, n + 1)

/-! Windows. -/

private def quantiles (times : Array Nat) : String :=
  let sorted := times.qsort (· < ·)
  let rank (percent : Nat) := ms (sorted[(sorted.size * percent + 99) / 100 - 1]?.getD 0)
  s!"count={sorted.size} p50={rank 50} p95={rank 95} p99={rank 99} max={rank 100}"

/-- Times in ms, nearest rank: of all, of each kind. -/
private def told' (window : String) (times : Array (Act × Nat)) : IO Unit := do
  IO.println s!"{window} act=all {quantiles (times.map Prod.snd)}"
  for (act, _) in shares do
    let mine := times.filterMap fun (what, time) => if what = act then some time else none
    if mine.size > 0 then IO.println s!"{window} act={act.name} {quantiles mine}"

/-- The mix up to operation `stop`: every caller sends the next one once the last is answered. -/
private def crowd (load : Load) (callers stop : Nat) (kept : Bool := true) :
    IO (Array (Act × Nat)) := do
  let tasks ← (List.range callers).mapM fun _ => IO.asTask (prio := .dedicated) do
    let caller ← IO.mkRef ({} : Caller)
    let mut times := #[]
    while true do
      let n ← load.next.modifyGet fun n => (n, if n < stop then n + 1 else n)
      if stop ≤ n then break
      let start ← IO.monoNanosNow
      let m := n - load.stocked
      let (what, own) := slotOf m
      let what ← act load caller n what own (m / 256)
      if kept then times := times.push (what, (← IO.monoNanosNow) - start)
    return times
  let mut all := #[]
  for task in tasks do all := all ++ (← IO.ofExcept (← IO.wait task))
  return all

/-- What one commit took. -/
private structure Commit where
  generation : Nat
  time : Nat
  cpu : Nat
  files : Nat
  bytes : Nat
  nodes : Nat
  synced : Nat
  named : Nat

/-- An operation of a caller that is alone, until the store rests behind it: a batch gives back what
it no longer needs after its answers. -/
private def single (load : Load) (caller : IO.Ref Caller) (what : Act) (own cycle : Nat) :
    IO Commit := do
  let n ← load.number
  let before ← load.calls.get
  let first ← cpu
  let start ← IO.monoNanosNow
  let came ← act load caller n what own cycle
  let time := (← IO.monoNanosNow) - start
  let answered ← cpu
  let behind ← others
  let mut (last, still) := (behind, 0)
  while still < 2 do
    IO.sleep 2
    let now ← others
    still := if now ≤ last + 20000 then still + 1 else 0
    last := now
  check s!"{what.name}: {came.name} in its place" (came = what)
  let after ← load.calls.get
  return {
    generation := (← load.engine.health).generation, time, cpu := answered - first + (last - behind)
    files := after.files - before.files, bytes := after.bytes - before.bytes
    nodes := after.nodes - before.nodes, synced := after.synced - before.synced
    named := after.named - before.named }

private def Commit.line (commit : Commit) : String :=
  s!"generation={commit.generation} ms={ms commit.time} cpu_us={commit.cpu / 1000} \
    files={commit.files} bytes={commit.bytes} nodes={commit.nodes} synced={commit.synced} \
    named={commit.named}"

/-- The first commit behind an opening writes every node of its streams again; the next ones. -/
private def firsts (load : Load) (count : Nat) : IO Unit := do
  let caller ← IO.mkRef ({} : Caller)
  for n in [0:count] do
    IO.println s!"first commit={n + 1} {(← single load caller .hit n 0).line}"

/-- One caller, the kinds in turn ⇒ each meets the directories as full as the others do. -/
private def alone (load : Load) (rounds : Nat) : IO Unit := do
  let caller ← IO.mkRef ({} : Caller)
  let kinds := shares ++ [(.provision, 1), (.noop, 1)]
  -- The first commits behind an opening write all nodes of their streams again: they are `firsts`'.
  for (what, _) in kinds do discard <| single load caller what 0 rounds
  let mut commits : Array (Array Commit) := .replicate kinds.length #[]
  for round in [0:rounds] do
    for ((what, share), at_) in kinds.zipIdx do
      if share = 1 && round % 8 != 0 then continue
      let commit ← single load caller what (round % share) (round / share)
      commits := commits.modify at_ (·.push commit)
      if round % (rounds / 4).max 1 = 0 then IO.println s!"fill act={what.name} {commit.line}"
  for ((what, _), at_) in kinds.zipIdx do
    let mine := commits[at_]?.getD #[]
    let mean (of_ : Commit → Nat) := (mine.map of_).sum / mine.size.max 1
    IO.println s!"alone act={what.name} {quantiles (mine.map Commit.time)} \
      cpu_us={mean Commit.cpu / 1000} files={mean Commit.files} bytes={mean Commit.bytes} \
      nodes={mean Commit.nodes} synced={mean Commit.synced} named={mean Commit.named}"

private def together (load : Load) (callers count : Nat) (window : String := "together") :
    IO Unit := do
  let generation := (← load.engine.health).generation
  let start ← IO.monoNanosNow
  let times ← crowd load callers ((← load.next.get) + count)
  let time := (← IO.monoNanosNow) - start
  told' s!"{window} callers={callers}" times
  IO.println s!"{window} callers={callers} per_second={times.size * 1000000000 / time} \
    runs={(← load.engine.health).generation - generation} operations={times.size}"

/-- Arrivals with exponential gaps of 200 ms on average; a time runs from the moment that an
operation was due. -/
private def steady (load : Load) (arrivals : Nat) : IO Unit := do
  let callers := (← (List.range 64).mapM fun _ => IO.mkRef ({} : Caller)).toArray
  let waiting ← IO.mkRef 0
  let busy ← IO.mkRef 0
  let mut random := mkStdGen 7
  let mut due ← IO.monoNanosNow
  let mut tasks := #[]
  let mut late := #[]
  for _ in [0:arrivals] do
    let (u, next) := randNat random 1 1000000
    random := next
    due := due + (Float.log (1000000 / u.toFloat) * 200000000).toUInt64.toNat
    repeat
      let now ← IO.monoNanosNow
      if due ≤ now then break
      IO.sleep ((due - now) / 1000000).toUInt32
    late := late.push ((← IO.monoNanosNow) - due)
    let n ← load.number
    let m := n - load.stocked
    let some caller := callers[n % 64]? | throw (IO.userError "a caller")
    waiting.modify (· + 1)
    let start := due
    tasks := tasks.push (← IO.asTask (prio := .dedicated) do
      let (what, own) := slotOf m
      let came ← try some <$> act load caller n what own (m / 256) catch error => do
        unless ((toString error).splitOn "\"busy\"").length = 2 do throw error
        busy.modify (· + 1)
        pure none
      waiting.modify (· - 1)
      return came.map (·, (← IO.monoNanosNow) - start))
  IO.sleep 10000
  let backlog ← waiting.get
  let times := (← tasks.mapM fun task => do IO.ofExcept (← IO.wait task)).filterMap id
  told' "steady" times
  IO.println s!"steady late {quantiles late} busy={← busy.get} backlog={backlog}"

/-- More at once than the inbox holds, every other one cancelled as soon as it is in. -/
private def flood (load : Load) (count : Nat) : IO Unit := do
  let mut tickets := #[]
  let mut busy := 0
  let mut cancelled := 0
  let start ← IO.monoNanosNow
  for n in [0:count] do
    let submission := small s!"{load.run}.flood.{n}"
    match ← load.engine.submit submission.sources submission.command with
    | .ok ticket =>
      if n % 2 = 1 then if ← ticket.cancel then cancelled := cancelled + 1
      tickets := tickets.push ticket
    | .error (.busy _) => busy := busy + 1
    | .error error => throw (IO.userError s!"flood: {shown (DevRender.runtimeError error)}")
  let sent := (← IO.monoNanosNow) - start
  let mut (taken, gone) := (0, 0)
  for ticket in tickets do
    let answer ← answerOf ticket
    if tagOf answer == "cancelled" then gone := gone + 1
    else
      discard <| created load "flood" (← said "flood" "created" answer)
      load.ledger.modify fun all => { all with operations := all.operations + 1 }
      taken := taken + 1
  check s!"flood: {taken} + {gone} + {busy} of {count}, {cancelled} cancelled"
    (taken + gone + busy = count && gone = cancelled)
  IO.println s!"flood sent={count} sent_ms={ms sent} created={taken} cancelled={gone} \
    busy={busy} answered_ms={ms ((← IO.monoNanosNow) - start)}"

private def queryOf (collection : String) (limit : Nat) (filter : Value := .object []) :
    Engine.Query :=
  { caller := founder, collection, filter, limit, budget := 1048576 }

/-- Every item of a collection, page after page, by the protocol that it has. -/
private partial def walked (engine : Engine) (collection : String) (limit : Nat := 1000)
    (visit : Value → IO Unit) : IO Unit := do
  let rec changes (since : Nat) : IO Unit := do
    let page ← must collection
      (← engine.page (queryOf collection limit (.object [("since", .int since)])))
    (arrayAt page "rows").forM visit
    if member page "more" == some (.bool true) then changes (numberAt page "last_seq")
  let rec positions (at_ : Nat) : IO Unit := do
    let page ← must collection (← engine.page (queryOf collection limit) at_)
    (arrayAt page "items").forM visit
    if present page "next_position" then positions (numberAt page "next_position")
  let rec cursors (page : Except RuntimeError Value) : IO Unit := do
    let page ← must collection page
    (arrayAt page "items").forM visit
    if let some (.str cursor) := member page "next_cursor" then
      if ← planted "page" then return
      cursors (← engine.continuePage cursor (queryOf collection limit))
  match collection with
  | "changes" => changes 0
  | "requests" => positions 0
  | _ => cursors (← engine.page (queryOf collection limit))

/-- Rows are read from the first to the last while `work` runs, + again. -/
private def beside (load : Load) (work : IO Unit) : IO Unit := do
  let over ← IO.mkRef false
  let reader ← IO.asTask (prio := .dedicated) do
    let mut walks := 0
    let items ← IO.mkRef 0
    let start ← IO.monoNanosNow
    repeat
      walked load.engine "rows" (visit := fun _ => items.modify (· + 1))
      walks := walks + 1
      if ← over.get then break
    return (walks, ← items.get, (← IO.monoNanosNow) - start)
  work
  over.set true
  let (walks, items, time) ← IO.ofExcept (← IO.wait reader)
  IO.println s!"beside walks={walks} items={items} us_an_item={time / 1000 / items.max 1}"

/-- The memory of this process' control group, now | at most: the kernel's part of it included. -/
private def group (what : String) : IO Nat := do
  let own := (((← IO.FS.readFile "/proc/self/cgroup").splitOn "::").getLastD "").trimAscii
  let text ← try IO.FS.readFile s!"/sys/fs/cgroup{own}/memory.{what}" catch _ => pure "0"
  return text.trimAscii.toString.toNat?.getD 0

private def standing (load : Load) (what : String) : IO Unit := do
  atRest
  let health ← load.engine.health
  let root ← view load.engine fun pin => pin.root
  let state := root.state
  let most := state.revisions.newest.foldl (fun most row => max most row.attempts.length) 0
  let head (name : String) (head : Head) := s!" {name}={head.count}/{head.blocks}"
  let layout := root.layout
  IO.println s!"{what} root={root.reference.digest.hex} operations={state.counters.operation} \
    generations={health.generation} requests={state.audits.length} rows={state.origins.length} \
    changes={state.revisions.length} answers={state.answers.length} \
    revisions={state.entries.length} attempts={most} objects={health.objects} \
    stored={health.bytes} cursors={health.cursors} resident={← memory "VmRSS"} \
    peak={← memory "VmHWM"} group={← group "current"} group_peak={← group "peak"}\
    {head "authority_blocks" layout.authority}\
    {head "request_blocks" layout.requests}{head "answer_blocks" layout.answers}\
    {head "change_blocks" layout.changes}"
  freshPeak

/-- All that a caller can read, as one digest; as much of it as the answers told. -/
private def settled (load : Load) : IO Unit := do
  let start ← IO.monoNanosNow
  if ← planted "lost" then load.ledger.modify fun all => { all with answers := all.answers + 1 }
  let told ← load.ledger.get
  let mut digest := if ← planted "item" then ByteArray.empty.push 0 else .empty
  let mut lengths := ""
  for (collection, wanted) in [("rows", told.rows), ("answers", told.answers),
      ("catalog", told.entries), ("requests", told.requests), ("changes", told.changes)] do
    let last ← IO.mkRef (Fvapi.Hash.sha256 (digest ++ collection.toUTF8))
    let count ← IO.mkRef 0
    walked load.engine collection (limit := if ← planted "page" then 10 else 1000) fun item => do
      count.modify (· + 1)
      last.modify fun last => Fvapi.Hash.sha256 (last ++ Fvapi.Json.print item)
    check s!"{collection}: {← count.get} items, {wanted} by the answers" ((← count.get) = wanted)
    lengths := s!"{lengths} {collection}={wanted}"
    digest ← last.get
  let state ← stateOf load.engine
  check s!"{state.counters.operation} operations, {told.operations} by the answers"
    (state.counters.operation = told.operations && state.entries.length = told.revisions)
  for (spec, seen) in told.hot do
    check s!"{spec}: {seen.times} counts from {seen.low} to {seen.high}"
      (seen.high + 1 = seen.low + seen.times)
  for (key, _, times) in told.keyed do check s!"{key}: made {times} times" (times = 1)
  let kinds := told.kinds.toArray.qsort fun a b => a.1 < b.1
  IO.println s!"kinds{String.join (kinds.toList.map fun (name, count) => s!" {name}={count}")} \
    again={told.again}"
  IO.println s!"says digest={Fvapi.Hash.hex digest}{lengths} \
    seconds={((← IO.monoNanosNow) - start) / 1000000000}"

/-- What pages cost: with few cursors open, with `count` of them, each over a root of its own; then
up to a limit (of a short list the handles, of a long one their bytes), where one more is refused;
behind their lifetime nothing of them is left. -/
private def pages (load : Load) (count : Nat) : IO Unit := do
  let engine := load.engine
  pageCosts engine
  atRest
  let before ← memory "VmRSS"
  let caller ← IO.mkRef ({} : Caller)
  for n in [0:count] do
    discard <| act load caller (← load.number) .failure n 0
    let page ← must "a page" (← engine.page (queryOf "rows" 1))
    check "a cursor" (present page "next_cursor")
  atRest
  let held := (← memory "VmRSS") - before
  IO.println s!"cursors roots={count} live={(← engine.health).cursors} \
    bytes_each={held / count.max 1}"
  pageCosts engine
  for (collection, limit) in [("catalog", 1), ("answers", 100)] do
    -- Eight readers: of one alone the first cursors can run out before the last one fits.
    let over := (← IO.monoMsNow) + (← limitsNow).cursorLifetime
    let readers ← (List.range 8).mapM fun _ => IO.asTask (prio := .dedicated) do
      let mut pages := 0
      while (← IO.monoMsNow) < over do
        let mut page ← engine.page (queryOf collection limit)
        repeat
          match page with
          | .error (.busy resource) => return (pages, resource)
          | .error error => throw (IO.userError (shown (DevRender.runtimeError error)))
          | .ok value =>
            pages := pages + 1
            let some (.str cursor) := member value "next_cursor" | break
            page ← engine.continuePage cursor (queryOf collection limit)
      return (pages, "")
    let told ← readers.mapM fun reader => do IO.ofExcept (← IO.wait reader)
    let some (_, refused) := told.find? (·.2 != "") |
      throw (IO.userError s!"{collection}: no limit met within a cursor's lifetime")
    -- What a page costs beside as many cursors as there may be: some that find no room, as long as
    -- the first cursors live.
    let mut times := #[]
    for _ in [0:100] do
      let start ← IO.monoNanosNow
      let page ← engine.page (queryOf collection limit)
      let time := (← IO.monoNanosNow) - start
      let .error (.busy _) := page | break
      times := times.push time
    IO.println s!"limit of={collection} pages={(told.map (·.1)).sum} \
      live={(← engine.health).cursors} refused={refused} \
      refused_us={(times.qsort (· < ·)).getD (times.size / 2) 0 / 1000} resident={← memory "VmRSS"}"
    IO.sleep (UInt32.ofNat ((← limitsNow).cursorLifetime + 1000))
    let page ← must "a page" (← engine.page (queryOf "rows" 1))
    check "one cursor" (present page "next_cursor" && (← engine.health).cursors = 1)
    atRest
    IO.println s!"expired live=1 before={before} resident={← memory "VmRSS"}"

private def opened' (root : Files.RootPath) (reads : Bool) (work : Load → IO Unit) : IO Unit := do
  let calls ← IO.mkRef {}
  let outside := counted calls (← Engine.Outside.system)
  let base ← memory "VmRSS"
  let first ← ticks
  let start ← IO.monoMsNow
  let engine ← told "open" (← Engine.open' (← settingsOf root) outside)
  IO.println s!"opened wall_ms={(← IO.monoMsNow) - start} cpu_ms={(← ticks) - first} \
    read={(← calls.get).read} start={base}"
  let load ← loaded engine calls
  standing load "opened"
  work load
  standing load "at_rest"
  if reads then settled load
  ended engine

private def stock (root : Files.RootPath) (count : Nat) (seed : String) : IO Unit := do
  let calls ← IO.mkRef {}
  let engine ← told "init" (← Engine.init (← settingsOf root) storeId founder
    (counted calls (← Engine.Outside.system)))
  for provision in provisions do expect "a descriptor" "provisioned" (← ask engine provision)
  let load ← loaded engine calls seed
  for n in [0:count] do
    admitted load s!"{seed}.stock.{n}" s!"{seed}.stock.{n}" 1
      (if n = 0 then 256 else if n % 50 = 0 then 32 else 2)
    load.ledger.modify fun all => { all with operations := all.operations + 1 }
  standing load "at_rest"
  settled load
  ended engine

/-- What the service's own load asks for beside the stock (`tests/serve/strain.py`): an entry with
so many revisions, every one a match of the same key; one with every field as wide as the wire lets
it be. -/
private def crowded (load : Load) (revisions : Nat) : IO Unit := do
  for n in [0:revisions] do admitted load s!"crowd.{n + 1}" "crowd" (n + 1) 1
  admitted load "widest" "widest" 1 256 (name := quotes) (code := some widestCode)
  load.ledger.modify fun all => { all with operations := all.operations + revisions + 1 }

/-- On with the mix until `cycles` of it are on record, + what each stretch of them took. -/
private def grown (load : Load) (callers cycles : Nat) : IO Unit := do
  let to := load.stocked + cycles * 256
  let size := max 1024 ((to - (← load.next.get)) / 64)
  while (← load.next.get) < to do
    let start ← load.next.get
    let before ← load.calls.get
    let generation := (← load.engine.health).generation
    let first ← ticks
    let clock ← IO.monoNanosNow
    let _ ← crowd load callers (min to (start + size)) (kept := false)
    let wall := (← IO.monoNanosNow) - clock
    let runs := ((← load.engine.health).generation - generation).max 1
    let after ← load.calls.get
    IO.println s!"grown operations={← load.next.get} runs={runs} \
      a_run: wall_us={wall / 1000 / runs} cpu_us={((← ticks) - first) * 1000 / runs} \
      files={(after.files - before.files) / runs} bytes={(after.bytes - before.bytes) / runs} \
      nodes={(after.nodes - before.nodes) / runs} \
      synced={(after.synced - before.synced) / runs} named={(after.named - before.named) / runs}"
    (← IO.getStdout).flush

def loadMain (args : List String) : IO Unit := do
  let named (path : String) : IO Files.RootPath := do
    let some root := Files.RootPath.ofString? path | throw (IO.userError s!"no path: {path}")
    return root
  let number (text : String) : IO Nat := do
    let some count := text.toNat? | throw (IO.userError s!"no number: {text}")
    return count
  let usage : IO Unit := throw (IO.userError "stock | grow | read | a window, see the file's head")
  match args with
  | ["stock", path, count, seed] => stock (← named path) (← number count) seed
  | ["grow", path, callers, cycles] =>
    let (callers, cycles) := (← number callers, ← number cycles)
    opened' (← named path) true (grown · callers cycles)
  | ["read", path] => opened' (← named path) true fun _ => return
  | [window, path, size] =>
    let (root, size) := (← named path, ← number size)
    match window with
    | "limits" => limitsOf root size
    | "crowd" => opened' root true (crowded · size)
    | "open" => opened' root false fun _ => return
    | "first" => opened' root true (firsts · size)
    | "alone" => opened' root true (alone · size)
    | "together" => opened' root true fun load => do
      together load 8 size
      together load 64 size
      beside load (together load 64 size "read-beside")
    | "steady" => opened' root true (steady · size)
    | "flood" => opened' root true (flood · size)
    | "pages" => opened' root true (pages · size)
    | "both" => opened' root true fun load => do
      let crowd ← IO.asTask (prio := .dedicated) (together load 64 (4 * size))
      pages load size
      IO.ofExcept (← IO.wait crowd)
    | _ => usage
  | _ => usage

end tests.store.cost

/-- An engine that a failed step left open keeps a thread: `main` would wait for it. -/
def main (args : List String) : IO Unit := do
  let rc ← try
      tests.store.cost.loadMain args
      pure 0
    catch error =>
      IO.println s!"FAIL {error}"
      pure 1
  (← IO.getStdout).flush
  IO.Process.exit rc
