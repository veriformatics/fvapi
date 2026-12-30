import Fvapi.Store.A3Overlay
import Fvapi.Store.OpeningKeys
import Fvapi.Store.Stored

/-! Opening a store: CURRENT's bytes → the closure of its generation, one object at a time → the
state that its authority replays to → every check of that state against the stored objects.

The shipped text of `Startup.lean` (its reference, which no program imports): the replay + the
checks share one decoded record an object, the replay reads the state through the overlay that a
commit uses, + every check over the whole state goes by key (`OpeningKeys.lean`).
`FvapiProof.Store.Opening` proves the same root, error + demands on every suspension that
`openingBegin` starts. -/
namespace Fvapi.Store

open Fvapi.Json

namespace Opening

open Startup

/-- What a witness reads of the state before its event. -/
structure Seen where
  latestRow : String → String → Option Row
  latestRevision : String → Nat
  /-- The generation of the last event, 0 before the first. -/
  generation : Nat
  /-- A caller's first request origin with an idempotency key. -/
  keyed : String → Option Origin

/-- `contextOf` with the last audit's actor in place of an equal one (C5). -/
def heldContext (state : State) (world : World) (effect : Value) : Except ReadError Context :=
  (contextOf world effect).map fun ctx => { ctx with actor := state.heldActor ctx.actor }

/-- Stored authority → a typed command + facts that re-derive it. Reviewed `ReplayFrom`
quantifies typed commands, so the witness projects stored records directly (decode's field
projections over `world.records`); the replay's guards + reconstruct's final checks decide
validity, so a witness can only fail to find an accepted command, never admit an invalid store.
request-replay names the first caller-owned keyed origin: replay appends only its audit + event. -/
def witness (seen : Seen) (state : State) (world : World) (effect : Value) :
    Except ReadError (Command × Facts) := do
  let caller := textAt effect "caller_id"
  match textAt effect "command" with
  | "provision" =>
    let some (.record ref) := objectRefOf (field effect "descriptor") | graph
    return (.provision caller ref, ⟨0, []⟩)
  | "issue-reference" =>
    let (_, receipt) ← record world (field effect "receipt") .deliveryReceipt
    return (.issue caller receipt, ⟨0, []⟩)
  | "request-created" =>
    let ctx ← heldContext state world effect
    let (_, origin) ← record world (field effect "origin") .rowOrigin
    let (_, row) ← record world (field effect "row") .rowRevision
    return (.request ctx ⟨textAt origin "statement",
        DevCommand.optionalString (field origin "keys") "artifact_sha256",
        DevCommand.optionalString origin "note"⟩
        (DevCommand.optionalString origin "idempotency_key"),
      ⟨numberAt row "updated_ms", [.candidate (textAt origin "id")]⟩)
  | "request-replay" =>
    let ctx ← heldContext state world effect
    let origin ← Startup.required (seen.keyed caller)
    let intent ← Startup.required origin.intent
    return (.request ctx intent origin.idempotency, ⟨ctx.received, []⟩)
  | "lookup-hit" | "lookup-miss-new" | "lookup-miss-coalesce" =>
    let ctx ← heldContext state world effect
    let (_, answer) ← record world (field effect "answer") .answer
    let result := field answer "result"
    let hit := textAt effect "command" == "lookup-hit"
    let rowEntropy ← if textAt effect "command" = "lookup-miss-new" then do
        let (_, row) ← record world (field effect "row") .rowRevision
        pure [Entropy.candidate (textAt row "id")]
      else pure []
    let issuance ← if hit then do
        let (_, receipt) ← record world (field effect "receipt") .deliveryReceipt
        pure (some receipt)
      else pure none
    let basis := field answer "basis"
    return (.lookup ⟨ctx, DevCommand.keys (field result "keys"), DevCommand.basis basis,
        numberAt basis "catalog_revision",
        if hit then some (DevCommand.entry (field result "entry")) else none, issuance⟩,
      ⟨numberAt answer "at_ms", rowEntropy ++ [.candidate (textAt answer "id")]⟩)
  | "check-answer" =>
    let ctx ← heldContext state world effect
    let (_, answer) ← record world (field effect "answer") .answer
    let result := field answer "result"
    let (_, issued) ← record world (field effect "receipt") .deliveryReceipt
    let some verified := DevCommand.verificationOf (field result "verification") | graph
    let basis := field answer "basis"
    return (.check ⟨ctx, DevCommand.basis basis, numberAt basis "catalog_revision",
        DevCommand.entry (field result "entry"), textAt result "spec_id",
        DevCommand.blob (field result "input"),
        DevCommand.blob (field (field result "output") "blob"),
        textAt result "verdict" == "accept", textAt result "coverage" == "full", verified, issued⟩,
      ⟨numberAt answer "at_ms", [.candidate (textAt answer "id")]⟩)
  | "row-update" =>
    let ctx ← heldContext state world effect
    let (_, payload) ← record world (field effect "row") .rowRevision
    let old ← Startup.required (seen.latestRow caller (textAt payload "id"))
    let attempt ← attemptAt world (← appendedAttempt world old payload)
    let (_, audit) ← record world (field effect "request") .requestRecord
    let some status := DevCommand.rowState (textAt payload "state") | graph
    -- A retained resolution is immutable; a new one names this command's audit ordinal.
    let resolved := match old.resolved with
      | some retained => some retained
      | none => (member payload "resolved").map fun supplied =>
          ⟨textAt supplied "statement", state.counters.request + 1⟩
    return (.update ⟨ctx, old.id, old.revision, textAt audit "route", status, resolved,
        (member payload "entry").map DevCommand.entry, DevCommand.optionalString payload "reason",
        attempt⟩,
      ⟨numberAt payload "updated_ms", []⟩)
  | "admit" =>
    let ctx ← heldContext state world effect
    let (_, payload) ← record world (field effect "entry") .entryRevision
    let (_, receipt) ← record world (field effect "receipt") .admissionReceipt
    let (row, attempt) ← match member effect "row" with
      | none => pure (none, none)
      | some reference => do
        let (_, rowPayload) ← record world reference .rowRevision
        let old ← Startup.required (seen.latestRow caller (textAt rowPayload "id"))
        let attempt ← attemptAt world (← appendedAttempt world old rowPayload)
        pure (some (old.id, old.revision), attempt)
    return (.admit ⟨ctx, ⟨⟨textAt payload "id", numberAt payload "revision"⟩, payload⟩,
        seen.latestRevision (textAt payload "id"), receipt, row, attempt⟩,
      ⟨numberAt payload "admitted_ms", []⟩)
  | "semantic-failure" =>
    let ctx ← heldContext state world effect
    let (_, audit) ← record world (field effect "request") .requestRecord
    let source : Basis := ⟨state.store, seen.generation, state.counters.operation,
      state.counters.operation, state.counters.catalog⟩
    return (.semanticFailure ⟨ctx, textAt audit "route", numberAt audit "status",
        textAt audit "outcome", source⟩, ⟨ctx.received, []⟩)
  | _ => graph

/-- Each caller's first request origin with an idempotency key. -/
abbrev KeyedOrigins := Std.TreeMap String Origin compare

def noteOrigin (keyed : KeyedOrigins) (origin : Origin) : KeyedOrigins :=
  if origin.kind == .request && origin.idempotency.isSome then
    keyed.insertIfNew origin.caller origin
  else keyed

/-- The replay after some events: the state + the overlay that answers its scans. -/
structure Replay where
  state : State
  overlay : A3Overlay := ⟨{}, {}, {}, {}, {}, {}, {}, {}, {}⟩
  keyed : KeyedOrigins := {}
  data : CandidateData

def Replay.seen (replay : Replay) : Seen where
  latestRow := latestRowA3 replay.overlay
  latestRevision := latestEntryRevisionA1 replay.overlay
  generation := headGenerationA5 replay.overlay.basis replay.state
  keyed := fun caller => replay.keyed.get? caller

/-- One accepted event. -/
def Replay.step (replay : Replay) (next : State) (data : CandidateData) : Replay where
  state := next
  overlay := replay.overlay.observe replay.state next
  keyed := (next.origins.drop replay.state.origins.length).foldl noteOrigin replay.keyed
  data := data

/-- The group from `before` published at `next`: its events become committed ones. -/
def Replay.publish (replay before : Replay) (next : State) : Replay :=
  let fresh := next.authority.drop before.state.authority.length
  { replay with
    state := next
    overlay := { replay.overlay with
      basis := (before.overlay.basis.extend fresh).withHead next
      gens := before.overlay.gens.extend fresh
      descNew := {} } }

/-- A group's stored events in order, each re-derived by the typed transition. -/
def replayEvents (world : World) : Replay → List Value → Except ReadError Replay
  | replay, [] => .ok replay
  | replay, value :: rest => do
    let data ← bindEffect replay.state world replay.data value
    let (command, facts) ← witness replay.seen replay.state world value
    let (next, .ok _, _) := typedProposalBy (a3Oracle replay.state replay.overlay) structuralPolicy
      replay.state command facts | graph
    if next.counters.operation ≠ replay.state.counters.operation + 1 then graph
    let event ← Startup.required next.authority.getLast?
    if eventValue data.address event ≠ value then graph
    replayEvents world (replay.step next data) rest

/-- One committed group = one reviewed typed `Batch` step of `ReplayFrom`: its events, then its
single generation publish. -/
def replayGroup (world : World) (before : Replay) (values : List Value) :
    Except ReadError Replay := do
  let replay ← replayEvents world before values
  if before.state.generation < maxNumber then
    return replay.publish before { replay.state with generation := before.state.generation + 1 }
  else graph

def replayGroups (world : World) : Nat → Replay → List Value → Except ReadError Replay
  | _, replay, [] => .ok replay
  | 0, _, _ :: _ => graph
  | fuel + 1, replay, value :: rest => do
    let generation := numberAt value "generation"
    if generation ≠ replay.state.generation + 1 then graph
    let group := value :: rest.takeWhile (fun v => numberAt v "generation" == generation)
    let remaining := rest.dropWhile (fun v => numberAt v "generation" == generation)
    let replay ← replayGroup world replay group
    if replay.state.generation ≠ generation then graph
    replayGroups world fuel replay remaining

def history (keys : StateKeys) (world : World) (head : Value) (stream : Stream)
    (items : List Value) : Except ReadError Head := do
  let selected ← Startup.required (historyHeadBy keys.generation world head stream)
  let actual := selected.root.toList.flatMap fun d => d.flatten.flatMap (blockItems world)
  if actual = items then return selected else graph

def view (limits : Limits) (keys : StateKeys) (state : State) (data : CandidateData)
    (world : World) (kind : IndexKind) (value : Value) : Except ReadError IndexView := do
  let covered := numberAt value "covered_operation"
  let count := numberAt value "tail_count"
  let bytes := numberAt value "tail_bytes"
  if ¬ (covered ≤ state.counters.operation ∧ count = state.counters.operation - covered ∧
      bytes = tailBytes (eventValue data.address) (state.authority.drop covered) ∧
      count ≤ limits.tailOperations ∧ bytes ≤ limits.tailBytes) then graph
  match member value "checkpoint" with
  | none => if covered = 0 then return ⟨none, covered, count, bytes⟩ else graph
  | some reference =>
    let (ref, checkpoint) ← record world reference .indexCheckpoint
    let source := field checkpoint "source"
    if textAt checkpoint "index" ≠ indexName kind ∨ numberAt source "operation" ≠ covered then
      graph
    let _ ← history keys world (field source "authority") .authority
      ((state.authority.take covered).map (eventValue data.address))
    let _ ← history keys world (field checkpoint "chunks") (.checkpoint kind)
      ((index (restrictKeyed state covered) kind).map (indexItemValue data.address))
    chunkOccupancy world (field checkpoint "chunks") kind
    return ⟨some ref, covered, count, bytes⟩

/-- Each kind's covered partition from its selected checkpoint's chunk directory (validated by
`view`), then the effects after its covered prefix. -/
def sidecars (keys : StateKeys) (state : State) (world : World) (views : IndexViews) :
    IndexSidecar :=
  indexKinds.foldl (init := {}) fun side kind =>
    let view := views.get kind
    let blocks := match view.checkpoint with
      | none => []
      | some reference =>
        match (world.records reference).bind fun payload =>
            historyHeadBy keys.generation world (field payload "chunks") (.checkpoint kind) with
        | some head => head.root.toList.flatMap Directory.flatten
        | none => []
    side.set kind (coveredChunks kind state view.covered blocks)

/-- `retained` = the visited objects as the root will hold them (`retainCache`). -/
def reconstruct (hash : Hash) (limits : Limits) (current generation : Value)
    (root : AnyRecordRef) (retained : Except ReadError CandidateData) (seen : List Visited)
    (world : World) (selected : List ObjectKey) : Except ReadError SealedRoot := do
  if ¬ limits.Valid then graph
  let values ← historyValues world (field generation "authority") .authority
  let initial ← retained
  let genesis : State := {
    store := textAt generation "store_id"
    founder := textAt generation "caller_id"
    generation := 0
    counters := {} }
  let replay ← replayGroups world values.length { state := genesis, data := initial } values
  let state := replay.state
  let data := replay.data
  if ¬ (state.generation = numberAt generation "number" ∧
      state.counters.operation = numberAt generation "last_operation" ∧
      state.counters.request = numberAt generation "last_request" ∧
      state.counters.answer = numberAt generation "last_answer" ∧
      state.counters.change = numberAt generation "last_change_seq" ∧
      state.counters.catalog = numberAt generation "catalog_revision") then graph
  if generationGroups (state.authority.map Event.generation) ≠ List.range' 1 state.generation then
    graph
  let keys := StateKeys.of state
  if ¬ keys.deliveriesExact state data.address then graph
  if ¬ (state.authority.flatMap Event.roots).all
      (keys.meaning state.founder data.address world) then graph
  if ¬ seen.all (keys.recordValid hash state world) then graph
  let authority ← history keys world (field generation "authority") .authority
    (state.authority.map (eventValue data.address))
  let requests ← history keys world (field generation "requests") .requests
    (state.audits.map fun audit => refValue (data.address (.audit audit.ordinal)))
  let answers ← history keys world (field generation "answers") .answers
    (state.answers.map fun answer => refValue (data.address (.answer answer.caller answer.id)))
  let changes ← history keys world (field generation "changes") .changes
    (state.revisions.map fun row =>
      refValue (data.address (.row row.caller row.id row.revision)))
  let mut views : IndexViews := {}
  for kind in indexKinds do
    let selected ← view limits keys state data world kind (field (field generation "views")
      (indexName kind))
    views := views.set kind selected
  return { state, data, layout := ⟨authority, requests, answers, changes, views⟩
           reference := root, current := encodeCurrent current, frozenSelected := selected
           live := LiveSet.advance {} (seen.filterMap (Visited.liveNew data))
             (some (objectKey (.record root))) none
           gens := keys.gens
           rows := RowIndex.ofState state
           chunks := sidecars keys state world views
           positions := keys.attempts
           points := PointSidecars.ofState state
           basisIdx := BasisIndex.ofState state }

/-- The visited objects, each with what the walk kept of it. -/
def paired (kept : Array (Option Known)) (cache : ReadCache) :
    List (CacheEntry × Option Known) :=
  cache.mapIdx fun position item => (item, (kept[position]?).join)

/-- `retainEntry` of an object whose record the walk kept: its own buffer, nothing decoded or
printed again. -/
def retainKept (hash : Hash) (data : CandidateData) (object : CacheEntry × Option Known) :
    Except ReadError CandidateData :=
  let (item, known) := object
  match known with
  | none => retainEntry hash data item
  | some seen =>
    if item.key.space = .record ∧ seen.bytes = item.bytes then do
      let reference : AnyRecordRef := ⟨seen.kind, hash item.bytes, item.bytes.size⟩
      let data ← data.putText reference item.bytes
      if objectKey (.record reference) = item.key then pure data else graph
    else retainEntry hash data item

/-- What follows the closure visit. -/
def afterVisit (hash : Hash) (limits : Limits) (current : Value) (root : AnyRecordRef)
    (loaded : Except ReadError ReadCache) (kept : Array (Option Known))
    (reads : List ObjectKey) : Except ReadError SealedRoot × List ObjectKey :=
  match loaded with
  | .error error => (.error error, reads)
  | .ok cache =>
    let caller := ((cached cache (objectKey (.record root))).bind fun item =>
      ownRecord item.bytes).map fun (_, generation) => textAt generation "caller_id"
    let objects := paired kept cache
    let retained := objects.foldlM (retainKept hash) {}
    let texts := match retained with
      | .ok data => data.texts caller
      | .error _ => fun _ => none
    let seen := objects.map fun (item, known) => visited texts known item
    let world := (VisitIndex.of seen).world
    match world.records root with
    | none => (graph, reads)
    | some generation =>
      if numberAt current "number" ≠ numberAt generation "number" then
        (.error (.corrupt .current), reads)
      else (reconstruct hash limits current generation root retained seen world reads, reads)

end Opening

def openingResume (hash : Hash) (limits : Limits) (acquired : ObjectKey → Option SourceRead)
    (suspended : StartupSuspended) : StartupStep :=
  match traverseUntil hash acquired suspended.traversal.fuel suspended.traversal.cache
      suspended.traversal.kept suspended.traversal.tasks suspended.traversal.readsRev with
  | .need key traversal => .need key { suspended with traversal }
  | .done (result, reads) kept => .done (Opening.afterVisit hash limits suspended.current
      suspended.root (result.map FastCache.toList) kept reads)

/-- An opening from CURRENT's bytes, one acquisition demand at a time: each `.need` names the next
object to read. -/
def openingBegin (hash : Hash) (limits : Limits) (current : Bytes)
    (acquired : ObjectKey → Option SourceRead) : StartupStep :=
  match decodeCurrent current with
  | .error error => .done (.error error, [])
  | .ok value =>
    match objectRefOf (field value "generation") with
    | some (.record root) => openingResume hash limits acquired
        ⟨value, root, ⟨addressKeyBudget, {}, #[], [.enter (.record root)], []⟩⟩
    | _ => .done (.error (.corrupt .graph), [])

end Fvapi.Store
