import Fvapi.Lookup
import FvapiSpec.Lookup
import tests.store.native.Library
import tests.store.native.Rig

/-! The lookup over a running engine (contract `docs/contracts/U5-lookup.md` L13): its replies word
for word, what goes on record with them, what admissions, other callers, a full table, missing
entropy, a failing disk + a close do to it. Each reply is also held to the reviewed text
(`FvapiSpec.Lookup.reply`, `matchesText`, `catalogText`, `entryText`) under an order that is
worked out here as L2 says it. In `FVAPI_NATIVE_DIR`, else `/dev/shm` or `/tmp`.
  fvapi-lookup-probe [NAME ...]        the cases, or those whose name contains a NAME
rc 0 | 1 a case failed | 3 a case hung. -/
namespace tests.lookup

open Fvapi.Json Fvapi.Sys Fvapi.Store
open Fvapi.Lookup (Ask Failure Reply)
open tests.store.native tests.store.native.Engine

/-! What should come. -/

/-- L1 + L2 by hand: the revisions that hold the keys, layer by layer, first those that no other one
left proves more than; in a layer the newest one first, then by the id. -/
private def orderOf (state : FvapiSpec.Store.State) (keys : FvapiSpec.Store.Keys) :
    List FvapiSpec.Store.EntryId := Id.run do
  let holds (entry : FvapiSpec.Store.Entry) (name : String) (key : Option String) : Bool :=
    key.all fun key => (arrayAt entry.payload "targets").any (textAt · name == key)
  let mut left := (state.entries.filter fun entry =>
    holds entry "spec_id" keys.spec && holds entry "statement_digest" keys.statement &&
      keys.artifact.all (textAt (field entry.payload "subject") "artifact_sha256" == ·)).map
        fun entry => (entry.identity, (arrayAt entry.payload "targets").map shown)
  let mut found := []
  for _ in [0:left.length] do
    let all := left
    let (under, layer) := all.partition fun (_, own) => all.any fun (_, other) =>
      own.all other.contains && other.any (!own.contains ·)
    found := found ++ (layer.map Prod.fst).mergeSort fun a b =>
      b.revision < a.revision || (a.revision == b.revision && a.id ≤ b.id)
    left := under
  return found

/-- The lists of a reply, each with the names of its count + its items. -/
private def listsOf (reply : Reply) : List (Value × String × String) :=
  if reply.status = 200 then [(field reply.body "other_matches", "count", "items")]
  else (arrayAt reply.body "keys").map (·, "matched_count", "matched")

private def cursorOf (list : Value) : Option String := (member list "next_cursor").bind Value.asStr?

private def cursorsOf (reply : Reply) : List (Option String) :=
  (listsOf reply).map fun (list, _) => cursorOf list

/-- The reply is the reviewed text over `state`, a cursor where a list goes on, nowhere else. -/
private def agrees (what : String) (state : State) (asked : Ask) (reply : Reply) : IO Unit := do
  let state := FvapiSpec.StoreModel.toState state
  let wanted := FvapiSpec.Lookup.reply state asked (orderOf state) (cursorsOf reply)
    (field reply.body "row")
  check s!"{what}: {reply.status} {shown reply.body}, not {wanted.status} {shown wanted.body}"
    (reply.status == wanted.status && shown reply.body == shown wanted.body)
  for (list, count, items) in listsOf reply do
    check s!"{what}: a cursor"
      ((cursorOf list).isSome == ((arrayAt list items).length < numberAt list count))

/-! What is asked. -/

private def asking (tag : String) (keys : Keys) (limit : Nat := 100) : Ask :=
  let (sources, context) := context tag "lookup" (Fvapi.Json.print (keysValue keys))
  { keys, limit, context, sources }

/-- By one who has time. -/
private def seek (engine : Engine) (asked : Ask) : IO (Except Failure Reply) :=
  Fvapi.Lookup.lookup engine asked (return true) 3

private def came (what : String) : Except Failure Reply → IO Reply
  | .ok reply => return reply
  | .error why => throw (IO.userError s!"{what}: {shown why.error}")

private def looked (what : String) (engine : Engine) (asked : Ask) : IO Reply := do
  came what (← seek engine asked)

private def fails (what wanted : String) (unsure : Bool) : Except Failure Reply → IO Unit
  | .ok reply => throw (IO.userError s!"{what}: answered {shown reply.body}")
  | .error why => check s!"{what}: {shown why.error}, {why.unsure}"
      (shown why.error == wanted && why.unsure == unsure)

private def rootOf (engine : Engine) : IO SealedRoot := do
  must "a root" (← engine.withRoot fun root _ => root)

/-- With what every admission names. -/
private def stocked (rig : Rig) (limits : Limits := limits) : IO Engine := do
  let engine ← begun rig limits
  for provision in provisions do expect "a descriptor" "provisioned" (← ask engine provision)
  return engine

private def shelving (engine : Engine) (id : String) (revision count : Nat)
    (artifact : Option String := none) (name : String := "Synthetic")
    (code : Option Value := none) : IO (Engine.Ticket × Shelved) := do
  let made (now generation : Nat) := admit s!"{id}-{revision}" id revision count now generation
    (name := name) (artifact := artifact) (code := code)
  return (← sendAlone engine fun now generation => (made now generation).1, (made 0 0).2)

private def shelve (engine : Engine) (id : String) (revision count : Nat)
    (artifact : Option String := none) (name : String := "Synthetic")
    (code : Option Value := none) : IO Shelved := do
  let (ticket, entry) ← shelving engine id revision count artifact name code
  expect s!"{id} {revision}" "admitted" (← answerOf ticket)
  return entry

private def digestOf (entry : Shelved) : String :=
  textAt (entry.targets.headD .null) "statement_digest"

/-- Until so many wait for the owner, the one in its hands with them. -/
private def waiting (engine : Engine) (count : Nat) : IO Unit := do
  while (← engine.health).waiting < count do IO.sleep 1

/-! The cases. -/

private def bundleText (entry : Shelved) : String :=
  let digest := textAt entry.archive "sha256"
  s!"\{\"packed_bytes\":{numberAt entry.archive "bytes"},\"path\":\"/v1/bundles/{digest}\"," ++
    s!"\"sha256\":\"{digest}\",\"unpacked_bytes\":1}"

/-- Two functions by their code, one without a name. -/
private def coded : Value := .object [("imports", .int 3), ("segments", .str "4 0 7"),
  ("data_bytes", .int 11), ("start", .int 5), ("functions", .arr [
    .object [("name", .str "calc"), ("fingerprint", .str ("cf1:" ++ "".pushn '1' 64)),
      ("things", .str "f4 t1 m0")],
    .object [("fingerprint", .str ("cf1:" ++ "".pushn '2' 64)), ("things", .str "f7 t0")]])]

private def codedText : String := "\"code\":{\"data_bytes\":11,\"functions\":[" ++
  s!"\{\"fingerprint\":\"cf1:{"".pushn '1' 64}\",\"name\":\"calc\",\"things\":\"f4 t1 m0\"}," ++
  s!"\{\"fingerprint\":\"cf1:{"".pushn '2' 64}\",\"things\":\"f7 t0\"}]," ++
  "\"imports\":3,\"segments\":\"4 0 7\",\"start\":5},"

/-- What the catalog says of an entry, `bundle` + `checker` before, `code` in between. -/
private def entryText (entry : Shelved) (bundle checker code : String := "") : String :=
  s!"\{{bundle}{checker}\"claim\":\"a synthetic claim\",{code}\"has_checker\":true," ++
    s!"\"id\":\"{entry.id}\",\"kind\":\"checker\",\"licence_spdx\":\"Apache-2.0\"," ++
    s!"\"revision\":{entry.revision},\"subject\":\{\"artifact_sha256\":\"{entry.artifact}\"," ++
    s!"\"name\":\"{entry.id}\"},\"targets\":{shown (.arr entry.targets)}," ++
    "\"terms\":\"provisional: internal evaluation only\"," ++
    s!"\"title\":\"{entry.id}\",\"toolchain\":\"lean-4.35.0\"}"

/-- Word for word as `docs/api.md` § Routes has them: a hit, one on a revision that a newer one has
replaced, a miss with three lists, the catalog in two pages with an admission in between, an entry's
revisions. -/
private def answers (root : Files.RootPath) : IO Unit := do
  let engine ← stocked (← Rig.new root)
  let old ← shelve engine "a" 1 2
  let new ← shelve engine "a" 2 3
  let b ← shelve engine "b" 1 1
  let c ← shelve engine "c" 1 1 (code := some coded)
  let told (what : String) (keys : Keys) (status : Nat) (wanted : Value → String) : IO Unit := do
    let asked := asking (what.replace " " "-") keys
    let state := (← rootOf engine).state
    let reply ← looked what engine asked
    agrees what state asked reply
    let wanted := wanted reply.body
    check s!"{what}: {reply.status} {shown reply.body}, not {status} {wanted}"
      (reply.status == status && shown reply.body == wanted)
  told "a hit" { spec := "a.000" } 200 fun _ =>
    s!"\{\"bundle\":{bundleText new},\"entry\":\"a\",\"other_matches\":\{\"count\":1," ++
      "\"items\":[{\"id\":\"a\",\"revision\":1}]},\"outcome\":\"hit\",\"revision\":2}"
  told "a replaced one" { artifact := some old.artifact } 200 fun _ =>
    s!"\{\"bundle\":{bundleText old},\"entry\":\"a\",\"other_matches\":\{\"count\":0," ++
      "\"items\":[]},\"outcome\":\"hit\",\"revision\":1}"
  told "a miss" ⟨some "a.000", some b.artifact, some (digestOf c)⟩ 404 fun body =>
    "{\"detail\":\"no entry holds every key\",\"error\":\"miss\",\"keys\":[" ++
      "{\"key\":\"spec_id\",\"matched\":[{\"id\":\"a\",\"revision\":2}," ++
      "{\"id\":\"a\",\"revision\":1}],\"matched_count\":2,\"value\":\"a.000\"}," ++
      "{\"key\":\"artifact_sha256\",\"matched\":[{\"id\":\"b\",\"revision\":1}]," ++
      s!"\"matched_count\":1,\"value\":\"{b.artifact}\"}," ++
      "{\"key\":\"statement_digest\",\"matched\":[{\"id\":\"c\",\"revision\":1}]," ++
      s!"\"matched_count\":1,\"value\":\"{digestOf c}\"}]," ++
      s!"\"row\":\{\"id\":\"{textAt (field body "row") "id"}\",\"state\":\"queued\"}}"
  let first ← must "the catalog" (← Fvapi.Lookup.catalog engine founder none 2)
  let some cursor := cursorOf first | throw (IO.userError "the catalog has no second page")
  let _ ← shelve engine "0" 1 1
  let second ← must "the rest" (← Fvapi.Lookup.catalog engine founder (some cursor) 2)
  let wanted := s!"\{\"catalog_revision\":4,\"entries\":[{entryText new},{entryText b}]," ++
    s!"\"next_cursor\":\"{cursor}\"}"
  check s!"the catalog: {shown first}, not {wanted}" (shown first == wanted)
  let wanted := s!"\{\"catalog_revision\":4,\"entries\":[{entryText c (code := codedText)}]}"
  check s!"the rest: {shown second}, not {wanted}" (shown second == wanted)
  for (number, entry, code) in [(none, new, ""), (some 1, old, ""), (some 2, new, ""),
      (none, c, codedText)] do
    let some found ← must "an entry" (← Fvapi.Lookup.entry engine entry.id number) |
      throw (IO.userError s!"no entry {entry.id} {number}")
    let wanted := entryText entry
      s!"\"admitted_ms\":{numberAt found "admitted_ms"},\"bundle\":{bundleText entry},"
      ("\"checker\":{\"coverage\":\"full\",\"declaration\":\"check\",\"spec_id\":" ++
        s!"\"{entry.id}.000\"},") code
    check s!"{entry.id} {number}: {shown found}, not {wanted}" (shown found == wanted)
  for (id, number) in [("a", some 3), ("d", none), ("d", some 1)] do
    check s!"{id} {number}" (← must "no entry" (← Fvapi.Lookup.entry engine id number)).isNone
  ended engine

/-- The catalog's pages: as many entries as fit into 1,048,576 bytes by the text of their records,
or a single longer one; each page says what the reviewed text says of them. -/
private def budgets (root : Files.RootPath) : IO Unit := do
  let limits := { limits with batchRetainedBytes := 536870912, queueRetainedBytes := 1073741824 }
  let engine ← stocked (← Rig.new root) limits
  for n in [0:7] do
    let _ ← shelve engine s!"a{n}" 1 256 (name := String.ofList (List.replicate 256 'x'))
  let _ ← shelve engine "b" 1 256 (name := String.ofList (List.replicate 1024 '"'))
  let _ ← shelve engine "c" 1 1
  let state := FvapiSpec.StoreModel.toState (← rootOf engine).state
  let mut cursor : Option String := none
  let mut sizes := []
  let mut from_ := 0
  let entries := state.entries.mergeSort fun a b => a.identity.id ≤ b.identity.id
  repeat
    let page ← must "a page" (← Fvapi.Lookup.catalog engine founder cursor 100)
    let count := (arrayAt page "entries").length
    let wanted := FvapiSpec.Lookup.catalogText 9
      (((entries.drop from_).take count).map (·.payload)) (cursorOf page)
    check s!"from {from_}" (shown page == shown wanted)
    sizes := (count, (Fvapi.Json.print page).size) :: sizes
    from_ := from_ + count
    cursor := cursorOf page
    if cursor.isNone then break
  IO.println s!"    pages: {sizes.reverse}"
  check "all of them" (from_ == 9)
  check "their sizes" (sizes.all fun (count, size) => 0 < count && (size ≤ 1048576 || count == 1))
  check "more than a page of matches may hold" (sizes.any fun (count, size) =>
    1 < count && 262144 < size)
  check "one that is longer" (sizes.any fun (count, size) => count == 1 && 1048576 < size)
  ended engine

/-- What goes on record with an answer: a hit's names the audit of the request, the picked revision,
its one archive, its terms, the profile that its admission names, the asker's own five fields, the
time of receipt; a miss offers nothing. -/
private def records (root : Files.RootPath) : IO Unit := do
  let engine ← stocked (← Rig.new root)
  let _ ← shelve engine "a" 1 1
  let entry ← shelve engine "a" 2 1
  let basis := (← rootOf engine).state
  let asked := asking "hit" { spec := "a.000" }
  let _ ← looked "a hit" engine asked
  let root ← rootOf engine
  let state := root.state
  let record (logical : LogicalRef) : IO (Value × Value) := do
    let snapshot ← must "a record" (logicalSnapshot root logical sha256)
    return (field snapshot "record", field snapshot "payload")
  let some answer := state.answers.newest.head? | throw (IO.userError "no answer")
  check "its keys + its pick" (answer.result == .lookup asked.keys (some ⟨"a", 2⟩))
  check "its basis" (answer.basis == ⟨basis.store, basis.generation, basis.counters.operation,
    basis.counters.operation, basis.counters.catalog⟩)
  let some audit := state.audits.newest.head? | throw (IO.userError "no audit")
  check "its audit" (audit.route == "lookup" && audit.status == 200 && audit.outcome == "hit" &&
    audit.ordinal == answer.request)
  let some (operation, _) := state.deliveries.newest.head? | throw (IO.userError "no receipt")
  let (_, receipt) ← record (.delivery operation)
  let (audited, _) ← record (.audit audit.ordinal)
  let (_, revision) ← record (.entry ⟨"a", 2⟩)
  let (_, admission) ← record (.admission ⟨"a", 2⟩)
  let actor := field asked.context "actor"
  let wanted := Value.object ([("event", .str "reference_issued"), ("request", audited),
    ("entry", entry.identity), ("offered", .arr [entry.archive]), ("terms", field revision "terms"),
    ("profile", field admission "profile"), ("at_ms", field asked.context "received_ms")] ++
    ["caller_id", "principal", "credential_id", "scope", "policy"].map fun name =>
      (name, field actor name))
  check s!"the receipt: {shown receipt}, not {shown wanted}" (shown receipt == shown wanted)
  let _ ← looked "a miss" engine (asking "miss" { spec := "b" })
  let state := (← rootOf engine).state
  check "a miss offers nothing" (state.deliveries.newest.length == 1 &&
    (state.answers.newest.head?.map (·.result)) == some (.lookup { spec := "b" } none) &&
    (state.audits.newest.head?.map fun audit => (audit.status, audit.outcome)) ==
      some (404, "miss"))
  ended engine

/-- An entry is admitted between the root of each of the first `times` attempts + its turn: the next
one starts over on the newest root; the third one is the last. The owner stands still at an entry of
its own until the attempt's command is in line behind the admission: with those two an attempt asks
for the time three times. -/
private def raced (times : Nat) (root : Files.RootPath) : IO Unit := do
  let rig ← Rig.new root
  let engine ← stocked rig
  let asked := asking "raced" { spec := "a.000" } (limit := 1)
  let (runs, _) ← rig.at_.get
  let (_, go) ← sendSlowly engine (.error .null)
  let _ ← shelving engine "a" 1 1
  let answer ← IO.asTask (prio := .dedicated) (seek engine asked)
  let mut go := go
  for n in [1:times + 1] do
    while (← rig.at_.get).1 < runs + 3 * n - 2 do IO.sleep 1
    waiting engine 3
    if n < times then
      let (_, next) ← sendSlowly engine (.error .null)
      let _ ← shelving engine "a" (n + 1) 1
      go
      go := next
    else go
  let answer ← IO.ofExcept (← IO.wait answer)
  let state := (← rootOf engine).state
  check "every admission" (state.entries.newest.length == times)
  if times < 3 then
    let reply ← came "raced" answer
    agrees "raced" state asked reply
    check "the newest one" (numberAt reply.body "revision" == times)
    check "one answer" (state.answers.newest.length == 1 && state.revisions.newest.isEmpty)
  else
    fails "three times" "{\"resource\":\"catalog\",\"tag\":\"busy\"}" false answer
    check "nothing on record" (state.answers.newest.isEmpty && state.revisions.newest.isEmpty)
  ended engine

/-- A miss tells its row as it is at the command's own place: claimed before it, released behind it
in the same run. -/
private def claimed (root : Files.RootPath) : IO Unit := do
  let engine ← stocked (← Rig.new root)
  let keys : Keys := { spec := "absent" }
  let first ← looked "a miss" engine (asking "a" keys)
  let row := textAt (field first.body "row") "id"
  let claim : Attempt := ⟨1, 1, 1, .active, 0, 10, none⟩
  let before := (← engine.health).generation
  let (_, go) ← sendSlowly engine (.error .null)
  let claims ← send engine (attempt "b" row 1 claim)
  let answer ← IO.asTask (prio := .dedicated) (looked "the same" engine (asking "c" keys))
  waiting engine 3
  let releases ← send engine (attempt "d" row 3
    { claim with version := 2, event := 2, state := .released, ended := some 5 })
  go
  expect "claimed" "updated" (← answerOf claims)
  let reply ← IO.ofExcept (← IO.wait answer)
  expect "released" "updated" (← answerOf releases)
  check "one run" ((← engine.health).generation == before + 1)
  let told := field reply.body "row"
  check s!"its row: {shown told}"
    (textAt told "id" == row && textAt told "state" == "being_proved")
  let some last := latestRow (← rootOf engine).state founder row | throw (IO.userError "no row")
  check "its row now" (last.state == .queued && last.count == 2 && last.revision == 4)
  ended engine

/-- Three lists of more than a hundred: refused whole for want of entropy or room at the third or
the first, what was drawn for it stays charged until its time is over; then all three followed, in
pages of other limits. A cursor is its caller's, its route's + its engine's. -/
private def lists (root : Files.RootPath) : IO Unit := do
  let limits := { limits with cursorHandles := 5 }
  let rig ← Rig.new root
  let engine ← stocked rig limits
  let mut a := default
  let mut b := default
  let mut c := default
  for n in [1:131] do
    if n ≤ 101 then a ← shelve engine "a" n 1
    if n ≤ 101 then b ← shelve engine "b" n 1 (some (sha256 "one".toUTF8).hex)
    c ← shelve engine "c" n 1
  let keys : Keys := ⟨some "a.000", some b.artifact, some (digestOf c)⟩
  let state := (← rootOf engine).state
  let usual ← rig.handles.get
  let left ← IO.mkRef 2
  rig.handles.set do
    if (← left.modifyGet fun n => (n, n - 1)) = 0 then return some (.errno 5)
    usual
  fails "no entropy for the third" "{\"tag\":\"entropy_unavailable\"}" false
    (← seek engine (asking "a" keys))
  rig.handles.set usual
  check "two stay charged" ((← engine.health).cursors == 2)
  rig.monotonic.modify (· + limits.cursorLifetime + 1)
  let asked := asking "b" keys
  let reply ← looked "three lists" engine asked
  agrees "three lists" state asked reply
  check "three cursors" ((cursorsOf reply).all Option.isSome && (← engine.health).cursors == 3)
  fails "no room for the third" "{\"resource\":\"cursor_handles\",\"tag\":\"busy\"}" false
    (← seek engine (asking "c" keys))
  let after := (← rootOf engine).state
  check "one answer in all" (after.answers.newest.length == 1 && after.counters.catalog == 332)
  fails "for the first" "{\"resource\":\"cursor_handles\",\"tag\":\"busy\"}" false
    (← seek engine (asking "d" keys))
  let [some one, some two, some three] := cursorsOf reply | throw (IO.userError "three cursors")
  let _ ← shelve engine "a" 102 2
  let order := orderOf (FvapiSpec.StoreModel.toState state)
  let further (what cursor : String) (limit : Nat) (keys : FvapiSpec.Store.Keys) (from_ : Nat) :
      IO (Option String) := do
    let page ← must what (← Fvapi.Lookup.further engine founder cursor limit)
    let all := order keys
    let wanted := FvapiSpec.Lookup.matchesText all.length
      (((all.drop from_).take limit).map FvapiSpec.Store.entryValue) (cursorOf page)
    check s!"{what}: {shown page}, not {shown wanted}" (shown page == shown wanted &&
      (cursorOf page).isSome == (from_ + limit < all.length))
    return cursorOf page
  let _ ← further "the first list" one 1000 ⟨some "a.000", none, none⟩ 100
  let _ ← further "once more" one 1 ⟨some "a.000", none, none⟩ 100
  let _ ← further "the second list" two 1000 ⟨none, some b.artifact, none⟩ 100
  refusal "a step without room" (.busy "cursor_handles")
    (← Fvapi.Lookup.further engine founder three 7)
  rig.monotonic.modify (· + limits.cursorLifetime - 1)
  for (who, what, page) in [
      ("someone", "another caller", Fvapi.Lookup.further engine "someone" three 7),
      (founder, "another route", Fvapi.Lookup.catalog engine founder (some three) 7)] do
    refusal s!"{who}: {what}" (.semantic .invalid) (← page)
  let _ ← further "the third list" three 1000 ⟨none, none, some (digestOf c)⟩ 100
  rig.monotonic.modify (· + 1)
  refusal "its time is over" (.semantic .invalid) (← Fvapi.Lookup.further engine founder three 7)
  -- One step holds one slot more until the page before it runs out.
  let asked := asking "e" { statement := some (digestOf c) } (limit := 10)
  let reply ← looked "a hit with others" engine asked
  let some cursor := (cursorsOf reply).head?.join | throw (IO.userError "no cursor")
  let mut cursor := cursor
  for (limit, from_) in [(7, 11), (1, 18), (50, 19), (30, 69)] do
    let page ← must "a step" (← Fvapi.Lookup.further engine founder cursor limit)
    let all := orderOf (FvapiSpec.StoreModel.toState (← rootOf engine).state)
      ⟨none, none, some (digestOf c)⟩
    let wanted := FvapiSpec.Lookup.matchesText (all.length - 1)
      (((all.drop from_).take limit).map FvapiSpec.Store.entryValue) (cursorOf page)
    check s!"from {from_}: {shown page}, not {shown wanted}" (shown page == shown wanted)
    cursor := (cursorOf page).getD ""
  check "as many as there may be" ((← engine.health).cursors == 5)
  refusal "no slot for one more" (.busy "cursor_handles")
    (← Fvapi.Lookup.further engine founder cursor 7)
  let last ← must "the rest" (← Fvapi.Lookup.further engine founder cursor 1000)
  check "the rest" ((arrayAt last "items").length == 31 && (cursorOf last).isNone)
  ended engine
  let engine ← opened (← Rig.new root (first := 2 ^ 64)) limits
  refusal "another engine" (.semantic .invalid) (← Fvapi.Lookup.further engine founder cursor 7)
  ended engine

/-- A close | a failed disk at each step of a lookup: before its root, before its command, in line,
in its run. Its caller hears that an answer may be on record where one may be. -/
private def lost (root : Files.RootPath) : IO Unit := do
  let closed := "{\"tag\":\"closed\"}"
  let stand (name : String) : IO (Rig × Engine) := do
    let rig ← Rig.new { root with name := s!"{root.name}-{name}" }
    let engine ← stocked rig
    for n in [1:4] do let _ ← shelve engine "a" n 1
    return (rig, engine)
  let asked := asking "lost" { spec := "a.000" } (limit := 1)
  let answersOf (name : String) : IO Nat := do
    let rig ← Rig.new { root with name := s!"{root.name}-{name}" } (first := 2 ^ 64)
    let engine ← opened rig
    let count := (← rootOf engine).state.answers.newest.length
    let _ ← looked "once more" engine asked
    ended engine
    return count
  let (_, engine) ← stand "before"
  ended engine
  fails "closed before" closed false (← seek engine asked)
  -- The reader stands in the draw of its cursor.
  let (rig, engine) ← stand "drawing"
  let (reached, go) ← stopped rig.handles
  let answer ← IO.asTask (prio := .dedicated) (seek engine asked)
  let _ ← IO.wait reached
  let close ← IO.asTask (prio := .dedicated) engine.close
  while !(← engine.health).closing do IO.sleep 1
  go
  fails "closed before its command" closed false (← IO.ofExcept (← IO.wait answer))
  check "closed" (← IO.ofExcept (← IO.wait close)).isNone
  check "nothing of it" ((← answersOf "drawing") == 0)
  let (rig, engine) ← stand "poisoned"
  let (reached, go) ← stopped rig.handles
  let answer ← IO.asTask (prio := .dedicated) (seek engine asked)
  let _ ← IO.wait reached
  rig.kernel.set fun _ _ call => return if writes call then some (.errno 5) else none
  expect "a failed run" "error stopped known_not_committed" (← ask engine (small "a"))
  rig.kernel.set fun _ _ _ => return none
  go
  fails "poisoned before its command" "{\"resource\":\"poisoned\",\"tag\":\"busy\"}" false
    (← IO.ofExcept (← IO.wait answer))
  fails "poisoned before" "{\"tag\":\"unavailable\"}" false
    (← seek engine asked)
  let _ ← engine.close
  check "nothing of it" ((← answersOf "poisoned") == 0)
  let (_, engine) ← stand "line"
  let (_, go) ← sendSlowly engine (.error .null)
  let answer ← IO.asTask (prio := .dedicated) (seek engine asked)
  waiting engine 2
  let close ← IO.asTask (prio := .dedicated) engine.close
  while !(← engine.health).closing do IO.sleep 1
  go
  fails "closed in line" closed false (← IO.ofExcept (← IO.wait answer))
  check "closed" (← IO.ofExcept (← IO.wait close)).isNone
  check "nothing of it" ((← answersOf "line") == 0)
  let mut index := 0
  let mut unsure := 0
  let mut again := true
  while again do
    let (rig, engine) ← stand s!"{index}"
    let (run, _) ← rig.at_.get
    let at_ := index
    let struck ← IO.mkRef false
    rig.kernel.set fun now place call => do
      if now ≠ run + 1 || place ≠ at_ then return none
      if let .random _ := call then return none
      struck.set true
      return some (.errno 5)
    let answer ← seek engine asked
    rig.kernel.set fun _ _ _ => return none
    let _ ← engine.close
    let count ← answersOf s!"{index}"
    match answer with
    | .ok _ => check s!"call {index}: answered, {count} on record" (count == 1)
    | .error why =>
      let status := textAt why.error "status"
      check s!"call {index}: {shown why.error}, {why.unsure}, {count} on record"
        (textAt why.error "tag" == "stopped" && why.unsure == (status == "indeterminate") &&
          (why.unsure || (status == "known_not_committed" && count == 0)))
      if why.unsure then unsure := unsure + 1
    again ← struck.get
    index := index + 1
  IO.println s!"    a failure at each of {index - 1} calls, {unsure} times of unknown fate"
  check "a run makes calls" (20 < index && 0 < unsure)

/-- The caller's time runs out at each place where it is asked for: before an attempt + before a
submission nothing goes on record, behind the commit the answer is there, untold. -/
private def late (root : Files.RootPath) : IO Unit := do
  let engine ← stocked (← Rig.new root)
  for n in [1:4] do let _ ← shelve engine "a" n 1
  let asked := asking "late" { spec := "a.000" } (limit := 1)
  for (lets, unsure, recorded, cursors) in [(0, false, 0, 0), (1, false, 0, 1), (2, true, 1, 2)] do
    let left ← IO.mkRef lets
    let still : IO Bool := left.modifyGet fun n => (0 < n, n - 1)
    fails s!"after {lets}" "{\"resource\":\"time\",\"tag\":\"busy\"}" unsure
      (← Fvapi.Lookup.lookup engine asked still 3)
    let told := (← rootOf engine).state.answers.newest.length
    let held := (← engine.health).cursors
    check s!"after {lets}: {told} on record, {held} cursors" (told == recorded && held == cursors)
  let _ ← looked "in time" engine asked
  ended engine

/-- The same answers from a store that has written its indexes anew + from one that was opened
again: only their cursors differ. -/
private def again (root : Files.RootPath) : IO Unit := do
  let limits := { limits with tailOperations := 16, cursorHandles := 4096 }
  let engine ← stocked (← Rig.new root) limits
  let mut entries := #[]
  for n in [1:13] do
    entries := entries.push (← shelve engine "a" n (n % 5 + 1))
    entries := entries.push (← shelve engine s!"b{n}" 1 (n % 3 + 1)
      (some (sha256 s!"{n % 4}".toUTF8).hex))
  let asks : List Keys := entries.toList.flatMap fun entry =>
    [{ spec := entry.spec.asStr? }, { artifact := some entry.artifact },
      { statement := some (digestOf entry) }, ⟨entry.spec.asStr?, some entry.artifact, none⟩,
      ⟨some "a.001", some entry.artifact, none⟩, ⟨some "a.002", none, some (digestOf entry)⟩]
  let told (engine : Engine) (tag : String) : IO (List String) := do
    let mut n := 0
    let mut texts := []
    for keys in asks do
      n := n + 1
      let asked := asking s!"{tag}{n}" keys (limit := n % 4 + 1)
      let state := (← rootOf engine).state
      let reply ← looked tag engine asked
      agrees s!"{tag}{n}" state asked reply
      let bare := (cursorsOf reply).foldl (init := shown reply.body) fun text cursor =>
        text.replace (cursor.getD "?") "?"
      texts := bare :: texts
    return texts
  let first ← told engine "x"
  check "a checkpoint" (checkpointed (← rootOf engine))
  let second ← told engine "y"
  check "the same" (first == second)
  ended engine
  let engine ← opened (← Rig.new root (first := 2 ^ 64)) limits
  let third ← told engine "z"
  check "the same from the disk" (first == third)
  ended engine

def cases : List (String × (Files.RootPath → IO Unit)) := [
  ("answers", answers), ("budgets", budgets), ("records", records), ("raced-once", raced 1),
  ("raced-twice", raced 2), ("raced-three-times", raced 3), ("claimed", claimed),
  ("lists", lists), ("late", late), ("lost", lost),
  ("again", again)]

end tests.lookup

def main (args : List String) : IO Unit := tests.store.native.Engine.exits <|
  tests.store.native.Engine.below "fvapi-lookup" fun directory =>
    tests.store.native.Engine.runCases directory "lookup" tests.lookup.cases args
