import FvapiSpec.Store.Snapshot

/-! Operational closure + typed reference bindings. Physical bytes are independent of logical
membership; previous-generation provenance is deliberately outside startup edges. -/
namespace FvapiSpec.Store

open Fvapi.Json

def jsonObject (fields : List (String × Value)) : Value :=
  .obj (fields.mergeSort fun a b => decide (a.1 ≤ b.1))

def optionalValue {α : Type} (name : String) (f : α → Value) (x : Option α) : List (String ×
  Value) :=
  x.toList.map fun a => (name, f a)

def blobValue (r : BlobRef) : Value := jsonObject [
  ("sha256", .str r.digest.hex), ("bytes", .int r.bytes)]

def refValue (r : AnyRecordRef) : Value := jsonObject [
  ("kind", .str (kindName r.kind)), ("sha256", .str r.digest.hex), ("bytes", .int r.bytes)]

def entryValue (r : EntryId) : Value := jsonObject [("id", .str r.id), ("revision", .int
  r.revision)]

def keysValue (k : Keys) : Value := jsonObject (
  optionalValue "spec_id" Value.str k.spec ++ optionalValue "artifact_sha256" Value.str
    k.artifact ++
  optionalValue "statement_digest" Value.str k.statement)

def objectRefOf (v : Value) : Option ObjectRef :=
  match member v "sha256", member v "bytes", member v "kind" with
  | some (.str h), some (.int n), none => some (.blob ⟨⟨h⟩, n.toNat⟩)
  | some (.str h), some (.int n), some (.str k) =>
      (kindOfName k).map fun kind => .record ⟨kind, ⟨h⟩, n.toNat⟩
  | _, _, _ => none

mutual
def references (v : Value) : List ObjectRef :=
  match objectRefOf v with
  | some ref => [ref]
  | none => match v with
    | .arr xs => referencesList xs
    | .obj fields => referencesMembers fields
    | _ => []
def referencesList : List Value → List ObjectRef
  | [] => [] | v :: vs => references v ++ referencesList vs
def referencesMembers : List (String × Value) → List ObjectRef
  | [] => [] | (_, v) :: rest => references v ++ referencesMembers rest
end

def payloadEdges (kind : Kind) (p : Value) : List ObjectRef :=
  if kind = .generation then
    match p with
    | .obj ms => referencesMembers (ms.filter fun kv => kv.1 != "previous")
    | _ => []
  else references p

structure World where
  bytes : ObjectRef → Option Bytes
  records : AnyRecordRef → Option Value

def World.recordAt (w : World) (ref : Value) : Option Value :=
  match objectRefOf ref with | some (.record r) => w.records r | _ => none

def Stored (hash : Hash) (w : World) (ref : ObjectRef) : Prop := ref.Valid ∧
  ∃ bytes, w.bytes ref = some bytes ∧ bytes.length = ref.bytes ∧ hash bytes = ref.digest ∧
    match ref with
    | .blob _ => True
    | .record r => ∃ p, w.records r = some p ∧ RecordEncoding r.kind p bytes

def Edge (w : World) (parent child : ObjectRef) : Prop :=
  ∃ r p, parent = .record r ∧ w.records r = some p ∧ child ∈ payloadEdges r.kind p

inductive Reachable (w : World) (roots : List ObjectRef) : ObjectRef → Prop
  | root {r : ObjectRef} : r ∈ roots → Reachable w roots r
  | child {parent child : ObjectRef} : Reachable w roots parent → Edge w parent child →
      Reachable w roots child

/-- A finite complete operational closure; rank excludes cycles, visited sharing is legal. -/
def ClosureValid (hash : Hash) (w : World) (roots : List ObjectRef) : Prop :=
  ∃ closure : List ObjectRef, closure.Nodup ∧
    (∀ ref, ref ∈ closure ↔ Reachable w roots ref) ∧
    (∀ ref ∈ closure, Stored hash w ref) ∧
    ∃ rank : ObjectRef → Nat, ∀ parent ∈ closure, ∀ child,
      Edge w parent child → rank child < rank parent

def rowStateName : RowState → String
  | .queued => "queued" | .beingProved => "being_proved" | .added => "added" | .declined =>
    "declined"

def attemptStateName : AttemptState → String
  | .active => "active" | .released => "released" | .expired => "expired" | .closed => "closed"

def attemptValue (caller row : String) (a : Attempt) : Value := jsonObject (
  [("caller_id", .str caller), ("row", .str row), ("number", .int a.number),
   ("version", .int a.version), ("event", .int a.event), ("state", .str (attemptStateName a.state)),
   ("claimed_ms", .int a.claimed), ("expires_ms", .int a.expires)] ++
  optionalValue "ended_ms" (fun n => .int n) a.ended)

def indexName : IndexKind → String
  | .entries => "entries" | .entryHeads => "entry-heads" | .spec => "spec"
  | .digest => "digest" | .subject => "subject" | .rows => "rows"
  | .openMiss => "open-miss" | .idempotency => "idempotency"

def streamValue : Stream → Value
  | .authority => jsonObject [("name", .str "authority")]
  | .requests => jsonObject [("name", .str "requests")]
  | .answers => jsonObject [("name", .str "answers")]
  | .changes => jsonObject [("name", .str "changes")]
  | .attempts caller row => jsonObject [("name", .str "attempts"),
      ("caller_id", .str caller), ("row", .str row)]
  | .evidence entry => jsonObject [("name", .str "evidence"), ("entry", entryValue entry)]
  | .checkpoint index => jsonObject [("name", .str "checkpoint"), ("index", .str (indexName index))]

def edgeValue (range : Range) (blocks : Nat) (ref : AnyRecordRef) : Value :=
  jsonObject [("first", .int range.first), ("last", .int range.last),
    ("count", .int range.count), ("blocks", .int blocks), ("object", refValue ref)]

def Directory.childrenValue : Directory → List Value
  | .leaf _ _ _ blocks => blocks.map fun b => edgeValue b.range 1 b.ref
  | .branch _ _ _ _ _ children => children.map fun child =>
      edgeValue child.range child.blocks child.ref.erase

def NodeMatches (d : Directory) (p : Value) : Prop :=
  field p "stream" = streamValue d.stream ∧ numberAt p "level" = d.level ∧
  numberAt p "first" = d.range.first ∧ numberAt p "last" = d.range.last ∧
  numberAt p "count" = d.range.count ∧ numberAt p "blocks" = d.blocks ∧
  arrayAt p "children" = d.childrenValue

inductive StoredDirectory (w : World) : Directory → Prop
  | leaf {ref : RecordRef .historyNode} {stream : Stream} {range : Range}
      {blocks : List Block} {p : Value} : w.records ref.erase = some p →
      NodeMatches (.leaf ref stream range blocks) p →
      (∀ block ∈ blocks, ∃ contents, w.records block.ref = some contents ∧
        (arrayAt contents "items").length = block.range.count ∧
        (match stream with
         -- E-A56 P19: a checkpoint chunk carries no ordinals (they come from the directory).
         | .checkpoint index => textAt contents "index" = indexName index
         | _ => field contents "stream" = streamValue stream ∧
             numberAt contents "first" = block.range.first ∧
             numberAt contents "last" = block.range.last)) →
      StoredDirectory w (.leaf ref stream range blocks)
  | branch {ref : RecordRef .historyNode} {stream : Stream} {range : Range}
      {level blocks : Nat} {children : List Directory} {p : Value} :
      w.records ref.erase = some p → NodeMatches (.branch ref stream range level blocks
        children) p →
      (∀ child ∈ children, StoredDirectory w child) →
      StoredDirectory w (.branch ref stream range level blocks children)

/-- `None` for a missing block is not an empty history: existence is separately required. -/
def blockItems (w : World) (block : Block) : List Value :=
  ((w.records block.ref).map fun p => arrayAt p "items").getD []

def HistoryDirectory (w : World) (head : Value) (stream : Stream)
    (items : List Value) (d : Directory) : Prop :=
  d.RootValid ∧ d.stream = stream ∧ StoredDirectory w d ∧
  field head "root" = refValue d.ref.erase ∧ numberAt head "level" = d.level ∧
  numberAt head "count" = d.range.count ∧ numberAt head "blocks" = d.blocks ∧
  items = d.flatten.flatMap (blockItems w)

def HistoryItems (w : World) (head : Value) (stream : Stream) (items : List Value) : Prop :=
  (HeadLocal head ∧ numberAt head "count" = 0 ∧ items = []) ∨
  ∃ d, HistoryDirectory w head stream items d

def introducedGeneration (s : State) (ref : LogicalRef) : Option Nat :=
  (s.authority.find? (fun event => event.roots.contains ref)).map Event.generation

def ExpectedStreamGeneration (s : State) (stream : Stream) (position : Nat) : Option Nat :=
  if position = 0 then none else match stream with
  | .authority => (s.authority[position - 1]?).map Event.generation
  | .requests => (s.audits[position - 1]?).bind fun audit =>
      introducedGeneration s (.audit audit.ordinal)
  | .answers => (s.answers[position - 1]?).bind fun answer =>
      introducedGeneration s (.answer answer.caller answer.id)
  | .changes => (s.revisions[position - 1]?).bind fun row =>
      introducedGeneration s (.row row.caller row.id row.revision)
  | .attempts caller id =>
      (s.revisions.find? fun row => row.caller == caller && row.id == id &&
        decide (position ≤ row.attempts.length)).bind fun row =>
          introducedGeneration s (.row caller id row.revision)
  | .evidence entry => introducedGeneration s (.admission entry)
  | .checkpoint _ => none

/-- Only the selected directory's own block descriptors carry this stream's ordinal space.
Full operational closure still traverses nested evidence/attempt histories separately. -/
def BlockGeneration (s : State) (w : World) (stream : Stream) (block : Block) : Prop :=
  block.stream = stream ∧ match w.records block.ref with
  | none => False
  | some segment =>
      if block.ref.kind = .segment then
        field segment "stream" = streamValue stream ∧
        ∀ offset ∈ List.range block.range.count,
          ExpectedStreamGeneration s stream (block.range.first + offset) =
            some (numberAt segment "generation")
      else match stream with
        | .checkpoint index => block.ref.kind = .indexChunk ∧
            textAt segment "index" = indexName index
        | _ => False

def HistoryGenerations (s : State) (w : World) (stream : Stream) (d : Directory) : Prop :=
  d.stream = stream ∧ ∀ block ∈ d.flatten, BlockGeneration s w stream block

def HistoryAt (s : State) (w : World) (head : Value) (stream : Stream)
    (items : List Value) : Prop :=
  (HeadLocal head ∧ numberAt head "count" = 0 ∧ items = []) ∨
  ∃ d, HistoryDirectory w head stream items d ∧ HistoryGenerations s w stream d

abbrev AddressMap := LogicalRef → AnyRecordRef

def originValue (address : AddressMap) (o : Origin) : Value := jsonObject (
  [("caller_id", .str o.caller), ("id", .str o.id),
   ("origin", .str (if o.kind = .request then "request" else "miss")),
   ("keys", keysValue o.keys), ("created_ms", .int o.created),
   ("request", refValue (address (.audit o.request)))] ++
  optionalValue "statement" (fun i : Intent => .str i.statement) o.intent ++
  optionalValue "note" Value.str (o.intent.bind Intent.note) ++
  optionalValue "idempotency_key" Value.str o.idempotency)

def rowValue (address : AddressMap) (attemptHead : Value) (r : Row) : Value := jsonObject (
  [("caller_id", .str r.caller), ("id", .str r.id), ("revision", .int r.revision),
   ("origin", refValue (address (.origin r.caller r.id))),
   ("state", .str (rowStateName r.state)), ("count", .int r.count),
   ("attempts", attemptHead), ("attempt_count", .int (attemptCount r.attempts)),
   ("attempt_events", .int r.attempts.length), ("seq", .int r.seq), ("updated_ms", .int
     r.updated)] ++
  optionalValue "resolved" (fun x => jsonObject [("statement", .str x.statement),
    ("request", refValue (address (.audit x.request)))]) r.resolved ++
  optionalValue "entry" entryValue r.entry ++ optionalValue "reason" Value.str r.reason)

def auditValue (contentRef : AnyRecordRef) (a : Audit) : Value := jsonObject [
  ("caller_id", .str a.context.actor.caller), ("principal", .str a.context.actor.principal),
  ("credential_id", .str a.context.actor.credential), ("scope", blobValue a.context.actor.scope),
  ("policy", blobValue a.context.actor.policy), ("route", .str a.route),
  ("received_ms", .int a.context.received), ("status", .int a.status),
  ("outcome", .str a.outcome), ("retention", .str "retained"), ("content", refValue contentRef)]

def basisValue (b : Basis) : Value := jsonObject [
  ("store_id", .str b.store), ("generation", .int b.generation),
  ("operation", .int b.operation), ("decision_operation", .int b.decisionOperation),
  ("catalog_revision", .int b.catalog)]

def verificationValue : CheckVerification → Value
  | .certificate ref => jsonObject [("status", .str "kernel_certificate"),
      ("certificate", blobValue ref)]
  | .compiled => jsonObject [("status", .str "compiled_evaluation")]
  | .failed => jsonObject [("status", .str "failed")]

def answerResultValue : AnswerResult → Value
  | .lookup keys entry => jsonObject (
      [("operation", .str "lookup"), ("keys", keysValue keys),
       ("outcome", .str (if entry.isSome then "hit" else "miss"))] ++
      optionalValue "entry" entryValue entry)
  | .check entry spec input output accept full verification => jsonObject [
      ("operation", .str "check"), ("entry", entryValue entry), ("spec_id", .str spec),
      ("input", blobValue input), ("output", jsonObject [("format", .str "fvapi.check-output.v1"),
        ("version", .int 1), ("blob", blobValue output)]),
      ("verdict", .str (if accept then "accept" else "reject")),
      ("coverage", .str (if full then "full" else "partial")),
      ("verification", verificationValue verification)]

def answerValue (address : AddressMap) (a : Answer) : Value := jsonObject [
  ("caller_id", .str a.caller), ("id", .str a.id), ("at_ms", .int a.atMs),
  ("request", refValue (address (.audit a.request))), ("basis", basisValue a.basis),
  ("result", answerResultValue a.result)]

def rootMember : LogicalRef → String
  | .entry _ => "entry" | .origin _ _ => "origin" | .row _ _ _ => "row"
  | .audit _ => "request" | .answer _ _ => "answer"
  | .admission _ | .delivery _ => "receipt" | .descriptor _ => "descriptor"

def eventValue (address : AddressMap) (e : Event) : Value := jsonObject (
  [("operation", .int e.operation), ("generation", .int e.generation),
   ("command", .str e.command), ("caller_id", .str e.caller)] ++
  e.roots.map (fun ref => (rootMember ref, refValue (address ref))))

def RelatedLists {α β : Type} (relation : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => relation a b ∧ RelatedLists relation as bs
  | _, _ => False

def CanonicalBlobValue (w : World) (reference value : Value) : Prop :=
  ∃ ref bytes, objectRefOf reference = some (.blob ref) ∧
    w.bytes (.blob ref) = some bytes ∧ FvapiSpec.Json.Outcome bytes (.ok value) ∧
    FvapiSpec.Json.Valid value ∧ bytes = FvapiSpec.Json.canonical value

def canonicalTargetNames (raw : Value) : List Value :=
  ((stringList (arrayAt (field raw "comparator") "targets")).eraseDups.mergeSort
    (fun a b => decide (a ≤ b))).map Value.str

/-- U2 profile fields bind tool/runtime/target identities; the independent captured execution
manifest binds the service build (which a U2 tool profile does not itself name). -/
def ProfileIdentities (descriptor raw execution targets : Value) : Prop :=
  field execution "profile_id" = field descriptor "profile_id" ∧
  field execution "build" = jsonObject [
    ("label", field (field descriptor "build") "label"),
    ("binary", field (field descriptor "build") "binary")] ∧
  field execution "runtime" = field (field descriptor "build") "runtime" ∧
  (∀ name ∈ ["label", "executable", "source"],
    field (field execution "comparator") name = field (field descriptor "comparator") name) ∧
  textAt (field raw "runtime") "sha256" =
    textAt (field (field descriptor "build") "runtime") "sha256" ∧
  textAt (field raw "comparator") "sha256" =
    textAt (field (field descriptor "comparator") "executable") "sha256" ∧
  textAt (field raw "comparator") "source_sha256" =
    textAt (field (field descriptor "comparator") "source") "sha256" ∧
  arrayAt targets "targets" = canonicalTargetNames raw ∧
  arrayAt (field execution "comparator") "targets" = arrayAt targets "targets"

def ProfileBytes (hash : Hash) (w : World) (descriptor raw : Value) : Prop :=
  ∃ ref bytes members,
    objectRefOf (field (field descriptor "profile") "blob") = some (.blob ref) ∧
    w.bytes (.blob ref) = some bytes ∧ FvapiSpec.Json.Outcome bytes (.ok (.obj members)) ∧
    raw = .obj members ∧ numberAt raw "version" = 2 ∧
    textAt raw "id" = textAt descriptor "profile_id" ∧
    textAt descriptor "profile_id" = "sha256:" ++
      (hash (FvapiSpec.Json.canonical (.obj (members.filter fun kv => kv.1 != "id")))).hex ∧
    ∃ execution targets,
      CanonicalBlobValue w (field (field descriptor "execution") "blob") execution ∧
      Denotes executionBlobSchema execution ∧
      CanonicalBlobValue w (field (field (field descriptor "comparator") "targets") "blob")
        targets ∧
      Denotes targetsBlobSchema targets ∧ ProfileIdentities descriptor raw execution targets

/-- Outer reference equality is U4's judgment; inner admission truth remains U12's. -/
def CrossRecord (hash : Hash) (s : State) (w : World) (kind : Kind) (p : Value) : Prop :=
  match kind with
  | .entryRevision => ∃ receipt, w.recordAt (field p "admission") = some receipt ∧
      field receipt "entry" = jsonObject [("id", field p "id"), ("revision", field p "revision")] ∧
      textAt receipt "caller_id" = textAt p "caller_id" ∧
      numberAt receipt "at_ms" = numberAt p "admitted_ms" ∧
      (∀ name ∈ ["subject", "targets", "archive", "unpacked_bytes"],
        field (field receipt "binding") name = field p name)
  | .rowOrigin => ∃ audit, w.recordAt (field p "request") = some audit ∧
      textAt audit "caller_id" = textAt p "caller_id" ∧
      textAt audit "route" = (if textAt p "origin" = "request" then "request" else "lookup")
  | .rowRevision => ∃ origin, w.recordAt (field p "origin") = some origin ∧
      textAt origin "id" = textAt p "id" ∧ textAt origin "caller_id" = textAt p "caller_id" ∧
      numberAt origin "created_ms" ≤ numberAt p "updated_ms" ∧
      (textAt origin "origin" = "request" → numberAt p "count" = 1 ∧ ¬ present p "resolved") ∧
      (∀ resolved ∈ member p "resolved", ∃ audit,
        w.recordAt (field resolved "request") = some audit ∧
        textAt audit "caller_id" = textAt p "caller_id" ∧ textAt audit "route" = "resolve")
  | .requestRecord => ∀ contentRef ∈ member p "content", ∃ content,
      w.recordAt contentRef = some content ∧ textAt content "caller_id" = textAt p "caller_id" ∧
      textAt content "route" = textAt p "route"
  | .answer => ∃ audit, w.recordAt (field p "request") = some audit ∧
      textAt audit "caller_id" = textAt p "caller_id" ∧
      textAt audit "route" = textAt (field p "result") "operation" ∧
      (textAt (field p "result") "operation" = "check" → ∃ content,
        w.recordAt (field audit "content") = some content ∧
        field content "body" = field (field p "result") "input")
  | .verificationProfile => ∃ raw, ProfileBytes hash w p raw
  | .evidence => ∃ profile raw challenge,
      w.recordAt (field p "profile") = some profile ∧ ProfileBytes hash w profile raw ∧
      w.recordAt (field p "challenge") = some challenge ∧
      textAt challenge "caller_id" = textAt p "caller_id" ∧
      (arrayAt p "kernels").map (fun run => textAt run "name") =
        (arrayAt raw "kernels").map (fun kernel => textAt kernel "name")
  | .admissionReceipt => ∃ evidence, HistoryAt s w (field p "evidence")
      (.evidence ⟨textAt (field p "entry") "id", numberAt (field p "entry") "revision"⟩) evidence ∧
      evidence ≠ [] ∧ RelatedLists (fun ref target => ∃ report,
        w.recordAt ref = some report ∧ field report "target" = target ∧
        field report "entry" = field p "entry" ∧ field report "challenge" = field p "challenge" ∧
        field report "profile" = field p "profile" ∧ textAt report "caller_id" = textAt p
          "caller_id")
        evidence (arrayAt (field p "binding") "targets")
  | .deliveryReceipt => ∃ audit, w.recordAt (field p "request") = some audit ∧
      (∀ name ∈ ["caller_id", "principal", "credential_id", "scope", "policy"],
        field audit name = field p name) ∧
      (∀ ref ∈ member p "answer", ∃ answer, w.recordAt ref = some answer ∧
        field answer "request" = field p "request" ∧
        textAt answer "caller_id" = textAt p "caller_id") ∧
      ∃ e ∈ s.entries, entryValue e.identity = field p "entry" ∧
        textAt e.payload "terms" = textAt p "terms" ∧
        ((field p "offered" = .arr [field e.payload "archive"] ∧
          ∀ answerRef ∈ member p "answer", ∀ answer,
            w.recordAt answerRef = some answer →
            textAt (field (field answer "result") "verification") "status" ≠ "kernel_certificate") ∨
         (member p "answer" = none ∧
          ∃ certificate, field p "offered" = .arr [field e.payload "archive", certificate]) ∨
         ∃ answerRef answer,
          member p "answer" = some answerRef ∧ w.recordAt answerRef = some answer ∧
          field (field answer "result") "entry" = field p "entry" ∧
          textAt (field (field answer "result") "verification") "status" = "kernel_certificate" ∧
          field p "offered" = .arr [field e.payload "archive",
            field (field (field answer "result") "verification") "certificate"])
  | _ => True

/-- Primary semantic facts are matched against complete stored payloads, not projection hashes. -/
def Meaning (s : State) (address : AddressMap) (w : World) (logical : LogicalRef)
    (ref : AnyRecordRef) (p : Value) : Prop :=
  ref = address logical ∧ w.records ref = some p ∧
  match logical with
  | .entry id => ref.kind = .entryRevision ∧ ∃ e ∈ s.entries, e.identity = id ∧ p = e.payload ∧
      field p "admission" = refValue (address (.admission id))
  | .origin caller id => ref.kind = .rowOrigin ∧ ∃ o ∈ s.origins,
      o.caller = caller ∧ o.id = id ∧ p = originValue address o
  | .row caller id rev => ref.kind = .rowRevision ∧ ∃ r ∈ s.revisions,
      r.caller = caller ∧ r.id = id ∧ r.revision = rev ∧
      p = rowValue address (field p "attempts") r ∧
      ∃ items, HistoryAt s w (field p "attempts") (.attempts caller id) items ∧
        RelatedLists (fun item a => ∃ stored, w.recordAt item = some stored ∧
          stored = attemptValue caller id a) items r.attempts
  | .audit ordinal => ref.kind = .requestRecord ∧ ∃ a ∈ s.audits, a.ordinal = ordinal ∧
      ∃ contentRef, contentRef.kind = .requestContent ∧
        w.records contentRef = some a.context.content ∧ p = auditValue contentRef a
  | .answer caller id => ref.kind = .answer ∧ ∃ a ∈ s.answers,
      a.caller = caller ∧ a.id = id ∧ p = answerValue address a
  | .admission id => ref.kind = .admissionReceipt ∧ (id, p) ∈ s.admissions
  | .delivery op => ref.kind = .deliveryReceipt ∧ (op, p) ∈ s.deliveries
  | .descriptor original => ref = original ∧ ref ∈ s.descriptors ∧
      textAt p "caller_id" = s.founder

/-- E-A87: where a receipt offers a certificate and names no answer, its event names one. -/
def AnswerRooted (event : Event) (receipt : Value) : Prop :=
  (arrayAt receipt "offered").length = 2 → member receipt "answer" = none →
    ∃ caller id, LogicalRef.answer caller id ∈ event.roots

def DeliveryEventExact (s : State) (address : AddressMap) : Prop :=
  ∀ event ∈ s.authority, ∀ delivery ∈ s.deliveries,
    LogicalRef.delivery delivery.1 ∈ event.roots → AnswerRooted event delivery.2 ∧
      (∀ audit ∈ s.audits, LogicalRef.audit audit.ordinal ∈ event.roots →
        field delivery.2 "request" = refValue (address (.audit audit.ordinal))) ∧
      (∀ answer ∈ s.answers, LogicalRef.answer answer.caller answer.id ∈ event.roots →
        (∀ declared ∈ member delivery.2 "answer",
          declared = refValue (address (.answer answer.caller answer.id))) ∧
        match answer.result with
        | .lookup _ none => False
        | .lookup _ (some identity) =>
            field delivery.2 "entry" = entryValue identity ∧
            ∃ entry, entryAt s identity = some entry ∧
              field delivery.2 "offered" = .arr [field entry.payload "archive"]
        | .check identity _ _ _ _ _ verification =>
            field delivery.2 "entry" = entryValue identity ∧
            ∃ entry, entryAt s identity = some entry ∧
              match verification with
              | .certificate ref =>
                  field delivery.2 "offered" = .arr [field entry.payload "archive", blobValue ref]
              | _ => field delivery.2 "offered" = .arr [field entry.payload "archive"])

def indexKinds : List IndexKind := [.entries, .entryHeads, .spec, .digest, .subject,
  .rows, .openMiss, .idempotency]

def indexItemValue (address : AddressMap) : IndexItem → Value
  | .entry e | .entryHead e => jsonObject [("entry", entryValue e),
      ("record", refValue (address (.entry e)))]
  | .spec key e => jsonObject [("spec_id", .str key), ("entry", entryValue e)]
  | .digest key e => jsonObject [("statement_digest", .str key), ("entry", entryValue e)]
  | .subject key e => jsonObject [("artifact_sha256", .str key), ("entry", entryValue e)]
  | .row caller id rev => jsonObject [("caller_id", .str caller), ("id", .str id),
      ("record", refValue (address (.row caller id rev)))]
  | .openMiss caller keys id rev => jsonObject [("caller_id", .str caller),
      ("keys", keysValue keys), ("id", .str id),
      ("record", refValue (address (.row caller id rev)))]
  | .idempotency caller key row => jsonObject [("caller_id", .str caller), ("key", .str key),
      ("origin", refValue (address (.origin caller row))), ("row", .str row)]

/-- E-A56 P21/P23: at most one selected chunk of the checkpoint holds fewer than 512 items (over
the valid stored directories at the head's root: the selected one is valid via `HistoryAt`). -/
def ChunkOccupancy (w : World) (head : Value) : Prop :=
  ∀ directory, directory.Valid → StoredDirectory w directory →
    field head "root" = refValue directory.ref.erase →
    (directory.flatten.filter fun block => block.range.count < 512).length ≤ 1

/-- Checkpoint source + exact authority suffix are checked against the independent stream. -/
def ViewRepresentation (limits : Limits) (s : State) (address : AddressMap) (w : World)
    (kind : IndexKind) (view : Value) : Prop :=
  let covered := numberAt view "covered_operation"
  covered ≤ s.counters.operation ∧
  numberAt view "tail_count" = s.counters.operation - covered ∧
  numberAt view "tail_bytes" = tailBytes (eventValue address) (s.authority.drop covered) ∧
  numberAt view "tail_count" ≤ limits.tailOperations ∧
  numberAt view "tail_bytes" ≤ limits.tailBytes ∧
  ((member view "checkpoint" = none ∧ covered = 0) ∨
    ∃ checkpointRef checkpoint items,
      member view "checkpoint" = some checkpointRef ∧ w.recordAt checkpointRef = some checkpoint ∧
      textAt checkpoint "index" = indexName kind ∧
      numberAt (field checkpoint "source") "operation" = covered ∧
      HistoryAt s w (field (field checkpoint "source") "authority") .authority
        ((s.authority.take covered).map (eventValue address)) ∧
      HistoryAt s w (field checkpoint "chunks") (.checkpoint kind)
        (items.map (indexItemValue address)) ∧
      ChunkOccupancy w (field checkpoint "chunks") ∧
      IndexExact (restrict s covered) kind items)

def StructuralKind (kind : Kind) : Prop := kind ∈ [.segment, .historyNode, .indexChunk,
  .indexCheckpoint, .generation, .verificationProfile]

def StructuralCallerExact (founder : String) (world : World) (roots : List ObjectRef) : Prop :=
  ∀ ref, Reachable world roots (.record ref) → StructuralKind ref.kind →
    ∀ payload, world.records ref = some payload → textAt payload "caller_id" = founder

/-- Full selected closure; generation.previous is provenance, every other dependency is eager. -/
def Representation (hash : Hash) (limits : Limits) (s : State) (address : AddressMap) (w : World)
    (root : RecordRef .generation) : Prop :=
  limits.Valid ∧ CommittedState s ∧ ReplayAuthority s ∧ DeliveryEventExact s address ∧
  ClosureValid hash w [.record root.erase] ∧
  (∀ logical ∈ s.authority.flatMap Event.roots, ∃ p,
    Meaning s address w logical (address logical) p) ∧
  (∀ ref, Reachable w [.record root.erase] (.record ref) →
    ∀ p, w.records ref = some p → CrossRecord hash s w ref.kind p) ∧
  ∃ generation, w.records root.erase = some generation ∧
    (∀ ref, Reachable w [.record root.erase] (.record ref) → StructuralKind ref.kind →
      ∀ p, w.records ref = some p → textAt p "caller_id" = textAt generation "caller_id") ∧
    textAt generation "caller_id" = s.founder ∧
    textAt generation "store_id" = s.store ∧ numberAt generation "number" = s.generation ∧
    numberAt generation "last_operation" = s.counters.operation ∧
    numberAt generation "last_request" = s.counters.request ∧
    numberAt generation "last_answer" = s.counters.answer ∧
    numberAt generation "last_change_seq" = s.counters.change ∧
    numberAt generation "catalog_revision" = s.counters.catalog ∧
    HistoryAt s w (field generation "authority") .authority (s.authority.map (eventValue address)) ∧
    HistoryAt s w (field generation "requests") .requests
      (s.audits.map fun a => refValue (address (.audit a.ordinal))) ∧
    HistoryAt s w (field generation "answers") .answers
      (s.answers.map fun a => refValue (address (.answer a.caller a.id))) ∧
    HistoryAt s w (field generation "changes") .changes
      (s.revisions.map fun r => refValue (address (.row r.caller r.id r.revision))) ∧
    (∀ kind ∈ indexKinds, ViewRepresentation limits s address w kind
      (field (field generation "views") (indexName kind)))

end FvapiSpec.Store
