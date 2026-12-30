import Fvapi.Store.AttemptPositions
import Fvapi.Store.Known
import Fvapi.Store.DescriptorPoints
import Fvapi.Store.IndexFast
import Fvapi.Store.IndexParts
import Fvapi.Store.LiveSet
import Fvapi.Store.PointSidecars
import Fvapi.Store.Texts

/-! Cost close C1b: what opening a store reads once per event or per record, by key. Each function
= the scan of `Graph.lean`, `GraphChecks.lean` or `Views.lean` that it names, on every input
(`FvapiProof.Store.OpeningKeys`): the maps are built once from the visited objects or from the
replayed state, never carried on. -/
namespace Fvapi.Store

open Fvapi.Json

namespace Opening

/-! ### Visited objects -/

/-- One visited object + its record, decoded once for every reader. -/
structure Visited where
  item : CacheEntry
  record : Option (Kind × Value)

/-- What the replayed state keeps of the record takes the held copies of its texts (C5); `known` =
the walk's own record of the object (C10). -/
def visited (texts : Texts) (known : Option Known) (item : CacheEntry) : Visited :=
  ⟨item, match item.key.space with
    | .blob => none
    | .record => (Known.recordOf known item.bytes).map fun (kind, payload) =>
        (kind, mapTexts texts.share payload)⟩

/-- `liveNewOf` over the bytes that `data` holds, the references read from the record that the visit
decoded. -/
def Visited.liveNew (data : CandidateData) (seen : Visited) : Option LiveNew :=
  match data.observe seen.item.key with
  | .bytes bytes =>
    let made (reference : ObjectRef) (edges : List ObjectRef) : Option LiveNew :=
      some ⟨objectKey reference, reference, bytes, edges.map data.shareRef⟩
    match seen.item.key.space, seen.record with
    | .blob, _ => made (data.shareRef (.blob ⟨seen.item.key.digest, bytes.size⟩)) []
    | .record, some (kind, payload) =>
      if bytes = seen.item.bytes then
        made (data.shareRef (.record ⟨kind, seen.item.key.digest, bytes.size⟩))
          (payloadEdges kind payload)
      else liveNewOf seen.item.key bytes
    | .record, none => liveNewOf seen.item.key bytes
  | _ => none

abbrev VisitIndex := Std.TreeMap (Bool × String) Visited cacheCompare

/-- The first object of a key wins, as in `cached`. -/
def VisitIndex.of (seen : List Visited) : VisitIndex :=
  seen.foldl (fun index seen => index.insertIfNew (cacheKeyOf seen.item.key) seen) {}

/-- `cacheWorld` of the visited objects. -/
def VisitIndex.world (index : VisitIndex) : World := {
  bytes := fun ref => (index.get? (cacheKeyOf (objectKey ref))).map fun seen => seen.item.bytes
  records := fun ref => do
    let seen ← index.get? (cacheKeyOf (objectKey (.record ref)))
    let (kind, payload) ← seen.record
    if kind = ref.kind then some payload else none
}

/-! ### The replayed state -/

/-- The replayed state's histories by reference, + what names a stream position's generation. -/
structure StateKeys where
  entries : Groups Entry
  origins : Groups Origin
  revisions : Groups Row
  audits : Groups Audit
  answers : Groups Answer
  admissions : Groups (EntryId × Value)
  deliveries : Groups (Nat × Value)
  descriptors : Groups AnyRecordRef
  events : Array Event
  auditAt : Array Audit
  answerAt : Array Answer
  rowAt : Array Row
  gens : GenIndex
  attempts : PositionIndex

def StateKeys.of (state : State) : StateKeys where
  entries := groupsOf (fun entry => genKey (.entry entry.identity)) state.entries
  origins := groupsOf (fun origin => genKey (.origin origin.caller origin.id)) state.origins
  revisions := groupsOf (fun row => genKey (.row row.caller row.id row.revision)) state.revisions
  audits := groupsOf (fun audit => genKey (.audit audit.ordinal)) state.audits
  answers := groupsOf (fun answer => genKey (.answer answer.caller answer.id)) state.answers
  admissions := groupsOf (fun item => genKey (.admission item.1)) state.admissions
  deliveries := groupsOf (fun item => genKey (.delivery item.1)) state.deliveries
  descriptors := groupsOf (fun ref => genKey (.descriptor ref)) state.descriptors
  events := (state.authority.drop 0).toArray
  auditAt := (state.audits.drop 0).toArray
  answerAt := (state.answers.drop 0).toArray
  rowAt := (state.revisions.drop 0).toArray
  gens := GenIndex.ofState state
  attempts := PositionIndex.ofState state

/-- `introducedGeneration state`. -/
def StateKeys.introduced (keys : StateKeys) (ref : LogicalRef) : Option Nat :=
  keys.gens.get? (genKey ref)

/-- `expectedStreamGeneration state`. -/
def StateKeys.generation (keys : StateKeys) (stream : Stream) (position : Nat) : Option Nat :=
  if position = 0 then none else match stream with
  | .authority => (keys.events[position - 1]?).map Event.generation
  | .requests => (keys.auditAt[position - 1]?).bind fun audit =>
      keys.introduced (.audit audit.ordinal)
  | .answers => (keys.answerAt[position - 1]?).bind fun answer =>
      keys.introduced (.answer answer.caller answer.id)
  | .changes => (keys.rowAt[position - 1]?).bind fun row =>
      keys.introduced (.row row.caller row.id row.revision)
  | .attempts caller id => (keys.attempts.first? caller id position).bind fun revision =>
      keys.introduced (.row caller id revision)
  | .evidence entry => keys.introduced (.admission entry)
  | .checkpoint _ => none

/-- `logicalMeaning state address world`: each arm's predicate on the items of its key. -/
def StateKeys.meaning (keys : StateKeys) (founder : String) (address : AddressMap) (world : World)
    (logical : LogicalRef) : Bool :=
  let ref := address logical
  let key := genKey logical
  match world.records ref with
  | none => false
  | some payload => match logical with
    | .entry identity => decide (ref.kind = .entryRevision) &&
        (keys.entries.at key).any (fun entry =>
          decide (entry.identity = identity ∧ payload = entry.payload ∧
            field payload "admission" = refValue (address (.admission identity))))
    | .origin caller id => decide (ref.kind = .rowOrigin) &&
        (keys.origins.at key).any (fun origin =>
          decide (origin.caller = caller ∧ origin.id = id ∧ payload = originValue address origin))
    | .row caller id revision => decide (ref.kind = .rowRevision) &&
        (keys.revisions.at key).any (fun row =>
          decide (row.caller = caller ∧ row.id = id ∧ row.revision = revision ∧
            payload = rowValue address (field payload "attempts") row) &&
          (match historyItemsBy keys.generation world (field payload "attempts")
              (.attempts caller id) with
           | none => false
           | some items =>
              let expected := row.attempts.map (attemptValue caller id)
              relatedLists (fun item event => recordCheck world item fun stored =>
                decide (stored = event)) items expected))
    | .audit ordinal => decide (ref.kind = .requestRecord) &&
        (keys.audits.at key).any (fun audit =>
          decide (audit.ordinal = ordinal) &&
          (match objectRefOf (field payload "content") with
           | some (.record content) => decide (content.kind = .requestContent ∧
              world.records content = some audit.context.content ∧
              payload = auditValue content audit)
           | _ => false))
    | .answer caller id => decide (ref.kind = .answer) &&
        (keys.answers.at key).any (fun answer =>
          decide (answer.caller = caller ∧ answer.id = id ∧ payload = answerValue address answer))
    | .admission identity => decide (ref.kind = .admissionReceipt) &&
        (keys.admissions.at key).any (fun item => decide (item.1 = identity ∧ item.2 = payload))
    | .delivery operation => decide (ref.kind = .deliveryReceipt) &&
        (keys.deliveries.at key).any (fun item => decide (item.1 = operation ∧ item.2 = payload))
    | .descriptor original => decide (ref = original ∧ ref ∈ keys.descriptors.at key) &&
        textAt payload "caller_id" == founder

/-- `deliveryAnswer` with its `entryAt` as a parameter. -/
def deliveryAnswerBy (entryAt : EntryId → Option Entry) (address : AddressMap) (delivery : Value)
    (answer : Answer) : Bool :=
  (member delivery "answer").all (fun declared =>
    decide (declared = refValue (address (.answer answer.caller answer.id)))) &&
  (match answer.result with
   | .lookup _ none => false
   | .lookup _ (some identity) => decide (field delivery "entry" = entryValue identity) &&
       (entryAt identity).any (fun entry =>
          decide (field delivery "offered" = .arr [field entry.payload "archive"]))
   | .check identity _ _ _ _ _ verification =>
       decide (field delivery "entry" = entryValue identity) &&
       (entryAt identity).any (fun entry => match verification with
          | .certificate ref =>
              decide (field delivery "offered" =
                .arr [field entry.payload "archive", blobValue ref])
          | _ => decide (field delivery "offered" = .arr [field entry.payload "archive"])))

/-- `deliveryEventsExact state`: an event's delivery root + its audit and answer roots name what
the scan over every delivery, audit and answer finds. -/
def StateKeys.deliveriesExact (keys : StateKeys) (state : State) (address : AddressMap) : Bool :=
  state.authority.all fun event => event.roots.all fun root => match root with
    | .delivery _ => (keys.deliveries.at (genKey root)).all fun delivery =>
        answerRooted event.roots delivery.2 && event.roots.all fun other => match other with
          | .audit _ => (keys.audits.at (genKey other)).all fun audit =>
              decide (field delivery.2 "request" = refValue (address (.audit audit.ordinal)))
          | .answer _ _ => (keys.answers.at (genKey other)).all fun answer =>
              deliveryAnswerBy (fun identity => (keys.entries.at (genKey (.entry identity))).head?)
                address delivery.2 answer
          | _ => true
    | _ => true

/-- `deliveryBinding state` on the entries that the receipt's exact `entry` tuple names. -/
def StateKeys.deliveryBinding (keys : StateKeys) (world : World) (payload : Value) : Bool :=
  let named : List Entry := match entryKeyOf? (field payload "entry") with
    | none => []
    | some (id, revision) => keys.entries.at (genKey (.entry ⟨id, revision⟩))
  named.any (receiptBinds world payload)

/-- `crossRecord hash state world`. -/
def StateKeys.cross (keys : StateKeys) (hash : Hash) (state : State) (world : World) (kind : Kind)
    (payload : Value) : Bool :=
  match kind with
  | .deliveryReceipt => recordCheck world (field payload "request") fun audit =>
      ["caller_id", "principal", "credential_id", "scope", "policy"].all (fun name =>
        decide (field audit name = field payload name)) &&
      (member payload "answer").all (fun ref => recordCheck world ref fun answer =>
        decide (field answer "request" = field payload "request" ∧
          textAt answer "caller_id" = textAt payload "caller_id")) &&
      keys.deliveryBinding world payload
  | _ => crossRecordBy keys.generation hash state world kind payload

/-- `recordCrossValid` + `structuralCallerMatches` of one visited object. -/
def StateKeys.recordValid (keys : StateKeys) (hash : Hash) (state : State) (world : World)
    (seen : Visited) : Bool :=
  match seen.item.key.space with
  | .blob => true
  | .record => match seen.record with
    | none => false
    | some (kind, payload) => keys.cross hash state world kind payload &&
      (!structuralKind kind ||
        (world.records ⟨kind, seen.item.key.digest, seen.item.bytes.size⟩).any fun payload =>
          textAt payload "caller_id" == state.founder)

/-! ### A checkpoint's covered prefix -/

/-- `restrict` with its reference test through a set of keys. -/
def restrictKeyed (s : State) (covered : Nat) : State :=
  let set : KeySet := (selectedRoots s covered).foldl (fun set root => set.insert (genKey root)) {}
  let entries := s.entries.keep fun e => set.contains (genKey (.entry e.identity))
  let origins := s.origins.keep fun o => set.contains (genKey (.origin o.caller o.id))
  let rows := s.revisions.keep fun r => set.contains (genKey (.row r.caller r.id r.revision))
  let audits := s.audits.keep fun a => set.contains (genKey (.audit a.ordinal))
  let answers := s.answers.keep fun a => set.contains (genKey (.answer a.caller a.id))
  { s with
    counters := ⟨covered, audits.length, answers.length, rows.length, entries.length⟩
    entries := entries
    origins := origins
    revisions := rows
    audits := audits
    answers := answers
    admissions := s.admissions.keep fun a => set.contains (genKey (.admission a.1))
    deliveries := s.deliveries.keep fun a => set.contains (genKey (.delivery a.1))
    descriptors := s.descriptors.keep fun ref => set.contains (genKey (.descriptor ref))
    authority := s.authority.keepPrefix covered }

/-- `IndexChunks.ofStartup`. -/
def coveredChunks (kind : IndexKind) (state : State) (covered : Nat) (blocks : List Block) :
    IndexChunks :=
  let restricted := restrictKeyed state covered
  (IndexChunks.ofCovered (index restricted kind) blocks).extend kind
    (state.entries.drop restricted.entries.length)
    (state.revisions.drop restricted.revisions.length)
    (state.origins.drop restricted.origins.length)

end Opening

end Fvapi.Store
