import Fvapi.Store.GraphValues

namespace Fvapi.Store

open Fvapi.Json

private def adjacentDecidable (ranges : List Range) : Decidable (AdjacentRanges ranges) :=
  match ranges with
  | [] | [_] => inferInstanceAs (Decidable True)
  | a :: b :: rest => by
    letI := adjacentDecidable (b :: rest)
    exact inferInstanceAs (Decidable (a.last + 1 = b.first ∧ AdjacentRanges (b :: rest)))

private instance (ranges : List Range) : Decidable (AdjacentRanges ranges) :=
  adjacentDecidable ranges

private instance (parent : Range) (children : List Range) :
    Decidable (RangesExact parent children) := by
  unfold RangesExact
  infer_instance

mutual
def directoryValid : Directory → Bool
  | .leaf ref stream summary blocks =>
    decide (ref.erase.Valid ∧ 0 < blocks.length ∧ blocks.length ≤ 1024 ∧
      RangesExact summary (blocks.map Block.range)) &&
    blocks.all (fun block => decide (block.stream = stream ∧ block.ref.Valid) &&
      (match stream with
       | .checkpoint _ => decide (block.ref.kind = .indexChunk)
       | _ => decide (block.ref.kind = .segment)))
  | .branch ref stream summary level blocks children =>
    if ¬ (ref.erase.Valid ∧ 0 < level ∧ level ≤ 5 ∧
        0 < children.length ∧ children.length ≤ 1024) then false
    else if ¬ directoriesValid children then false
    else if ¬ children.all (fun child => decide (child.stream = stream ∧ child.level + 1 = level))
      then false
    else decide (RangesExact summary (children.map Directory.range) ∧
      blocks = (children.map Directory.blocks).sum ∧
      (∀ child ∈ children.dropLast, child.blocks = blockCapacity child.level) ∧
      blocks ≤ blockCapacity level)

def directoriesValid : List Directory → Bool
  | [] => true
  | head :: rest => directoryValid head && directoriesValid rest
end

def rootDirectoryValid (directory : Directory) : Bool :=
  if directoryValid directory then decide (directory.range.first = 1 ∧
    directory.blocks ≤ maxNumber ∧
    (directory.level = 0 ∨ 1024 ^ directory.level < directory.blocks)) &&
    (match directory with
     | .branch _ _ _ _ _ children => decide (2 ≤ children.length)
     | _ => true)
  else false

def nodeMatches (directory : Directory) (payload : Value) : Bool :=
  decide (field payload "stream" = streamValue directory.stream ∧
    numberAt payload "level" = directory.level ∧
    numberAt payload "first" = directory.range.first ∧
    numberAt payload "last" = directory.range.last ∧
    numberAt payload "count" = directory.range.count ∧
    numberAt payload "blocks" = directory.blocks ∧
    arrayAt payload "children" = directory.childrenValue)

def rangeOf (payload : Value) : Range :=
  ⟨numberAt payload "first", numberAt payload "last", numberAt payload "count"⟩

def historyRef? (value : Value) : Option (RecordRef .historyNode) := do
  let .record ref ← objectRefOf value | none
  if ref.kind = .historyNode then some ⟨ref.digest, ref.bytes⟩ else none

def leafBlock? (stream : Stream) (value : Value) : Option Block := do
  let .record ref ← objectRefOf (field value "object") | none
  let expected := match stream with | .checkpoint _ => Kind.indexChunk | _ => .segment
  if ref.kind = expected then some ⟨stream, rangeOf value, ref⟩ else none

def blockStored (world : World) (stream : Stream) (block : Block) : Bool :=
  match world.records block.ref with
  | none => false
  | some payload =>
    if ¬ PayloadAdmissible block.ref.kind payload then false
    else decide ((arrayAt payload "items").length = block.range.count) &&
      (match stream with
       -- E-A56 P19: a checkpoint chunk carries no ordinals (they come from the directory).
       | .checkpoint index => decide (textAt payload "index" = indexName index)
       | _ => decide (field payload "stream" = streamValue stream ∧
           numberAt payload "first" = block.range.first ∧
           numberAt payload "last" = block.range.last))

/-- Six levels cover the complete v1 directory domain (root level≤5). -/
def directoryAt? : Nat → World → Stream → RecordRef .historyNode → Option Directory
  | 0, _, _, _ => none
  | fuel + 1, world, stream, ref => do
    let payload ← world.records ref.erase
    if ¬ PayloadAdmissible .historyNode payload then none
    else if field payload "stream" ≠ streamValue stream then none
    else
      let level := numberAt payload "level"
      let directory ←
        if level = 0 then do
          let blocks ← (arrayAt payload "children").mapM (leafBlock? stream)
          if blocks.all (blockStored world stream) then
            some (Directory.leaf ref stream (rangeOf payload) blocks)
          else none
        else do
          let children ← (arrayAt payload "children").mapM fun edge => do
            let child ← historyRef? (field edge "object")
            directoryAt? fuel world stream child
          some (Directory.branch ref stream (rangeOf payload) level
            (numberAt payload "blocks") children)
      if directoryValid directory && nodeMatches directory payload then some directory else none

def blockItems (world : World) (block : Block) : List Value :=
  ((world.records block.ref).map fun payload => arrayAt payload "items").getD []

def introducedGeneration (state : State) (ref : LogicalRef) : Option Nat :=
  (state.authority.find? (fun event => event.roots.contains ref)).map Event.generation

def expectedStreamGeneration (state : State) (stream : Stream) (position : Nat) : Option Nat :=
  if position = 0 then none else match stream with
  | .authority => (state.authority[position - 1]?).map Event.generation
  | .requests => (state.audits[position - 1]?).bind fun audit =>
      introducedGeneration state (.audit audit.ordinal)
  | .answers => (state.answers[position - 1]?).bind fun answer =>
      introducedGeneration state (.answer answer.caller answer.id)
  | .changes => (state.revisions[position - 1]?).bind fun row =>
      introducedGeneration state (.row row.caller row.id row.revision)
  | .attempts caller id =>
      (state.revisions.find? fun row => row.caller == caller && row.id == id &&
        decide (position ≤ row.attempts.length)).bind fun row =>
          introducedGeneration state (.row caller id row.revision)
  | .evidence entry => introducedGeneration state (.admission entry)
  | .checkpoint _ => none

def blockGeneration (state : State) (world : World) (stream : Stream)
    (block : Block) : Bool :=
  if block.stream ≠ stream then false else match world.records block.ref with
  | none => false
  | some payload =>
    if block.ref.kind = .segment then decide (field payload "stream" = streamValue stream) &&
      (List.range block.range.count).all (fun offset =>
        decide (expectedStreamGeneration state stream (block.range.first + offset) =
          some (numberAt payload "generation")))
    else match stream with
      | .checkpoint index => decide (block.ref.kind = .indexChunk ∧
          textAt payload "index" = indexName index)
      | _ => false

/-- Decode/check one immutable head; preserve its selected directory for append/replay. -/
def historyHead? (state : State) (world : World) (head : Value) (stream : Stream) : Option Head :=
  if ¬ HeadLocal head then none
  else if numberAt head "count" = 0 then some ⟨stream, 0, 0, none⟩
  else do
    let ref ← historyRef? (field head "root")
    let directory ← directoryAt? 6 world stream ref
    if rootDirectoryValid directory &&
        decide (field head "root" = refValue directory.ref.erase ∧
          numberAt head "level" = directory.level ∧
          numberAt head "count" = directory.range.count ∧
          numberAt head "blocks" = directory.blocks) &&
        directory.flatten.all (blockGeneration state world stream) then
      some ⟨stream, directory.range.count, directory.blocks, some directory⟩
    else none

/-- Stored leaf summaries bound every per-segment ordinal scan before it is allocated. -/
def historyItems? (state : State) (world : World) (head : Value) (stream : Stream) :
    Option (List Value) := do
  let selected ← historyHead? state world head stream
  return selected.root.toList.flatMap fun directory => directory.flatten.flatMap (blockItems world)

def structuralKind (kind : Kind) : Bool :=
  [.segment, .historyNode, .indexChunk, .indexCheckpoint, .generation,
    .verificationProfile].contains kind

def structuralCallerMatches (world : World) (founder : String) (item : CacheEntry) : Bool :=
  match item.key.space with
  | .blob => true
  | .record =>
    match Fvapi.Json.decode item.bytes.toByteArray with
    | .error _ => false
    | .ok envelope =>
      match kindOfName (textAt envelope "kind") with
      | none => false
      | some kind =>
        if structuralKind kind then
          (world.records ⟨kind, item.key.digest, item.bytes.length⟩).any fun payload =>
            textAt payload "caller_id" == founder
        else true

def recordCheck (world : World) (ref : Value) (check : Value → Bool) : Bool :=
  match world.recordAt ref with | none => false | some payload => check payload

def canonicalBlob? (world : World) (reference : Value) : Option Value := do
  let .blob ref ← objectRefOf reference | none
  let bytes ← world.bytes (.blob ref)
  let .ok value := Fvapi.Json.decode bytes.toByteArray | none
  if bytes = (Fvapi.Json.print value).data.toList then some value else none

def canonicalTargetNames (raw : Value) : List Value :=
  ((stringList (arrayAt (field raw "comparator") "targets")).eraseDups.mergeSort
    (fun a b => decide (a ≤ b))).map Value.str

def profileIdentities (descriptor raw execution targets : Value) : Bool :=
  decide (field execution "profile_id" = field descriptor "profile_id" ∧
    field execution "build" = jsonObject [
      ("label", field (field descriptor "build") "label"),
      ("binary", field (field descriptor "build") "binary")] ∧
    field execution "runtime" = field (field descriptor "build") "runtime" ∧
    textAt (field raw "runtime") "sha256" =
      textAt (field (field descriptor "build") "runtime") "sha256" ∧
    textAt (field raw "comparator") "sha256" =
      textAt (field (field descriptor "comparator") "executable") "sha256" ∧
    textAt (field raw "comparator") "source_sha256" =
      textAt (field (field descriptor "comparator") "source") "sha256" ∧
    arrayAt targets "targets" = canonicalTargetNames raw ∧
    arrayAt (field execution "comparator") "targets" = arrayAt targets "targets") &&
  ["label", "executable", "source"].all (fun name =>
    decide (field (field execution "comparator") name = field (field descriptor "comparator") name))

def profileDetails? (world : World) (descriptor raw : Value) : Option Value := do
  let execution ← canonicalBlob? world (field (field descriptor "execution") "blob")
  let targets ← canonicalBlob? world
    (field (field (field descriptor "comparator") "targets") "blob")
  if decide (Denotes executionBlobSchema execution ∧ Denotes targetsBlobSchema targets) &&
      profileIdentities descriptor raw execution targets then some raw else none

/-- Parse only the explicitly versioned identity blobs; transport content stays opaque. -/
def profileRaw? (hash : Hash) (world : World) (descriptor : Value) : Option Value := do
  let .blob ref ← objectRefOf (field (field descriptor "profile") "blob") | none
  let bytes ← world.bytes (.blob ref)
  let .ok (.obj members) := Fvapi.Json.decode bytes.toByteArray | none
  let raw := Value.obj members
  if ¬ (numberAt raw "version" = 2 ∧ textAt raw "id" = textAt descriptor "profile_id" ∧
      textAt descriptor "profile_id" = "sha256:" ++
        (hash (Fvapi.Json.print (.obj (members.filter fun kv => kv.1 != "id"))).data.toList).hex)
    then none
  else profileDetails? world descriptor raw

def relatedLists (relation : Value → Value → Bool) : List Value → List Value → Bool
  | [], [] => true
  | a :: rest, b :: tail => relation a b && relatedLists relation rest tail
  | _, _ => false

def deliveryBinding (state : State) (world : World) (payload : Value) : Bool :=
  state.entries.any fun entry =>
    decide (entryValue entry.identity = field payload "entry" ∧
      textAt entry.payload "terms" = textAt payload "terms") &&
    ((decide (field payload "offered" = .arr [field entry.payload "archive"]) &&
      (member payload "answer").all (fun reference =>
        (world.recordAt reference).all (fun answer =>
          decide (textAt (field (field answer "result") "verification") "status" ≠
            "kernel_certificate")))) ||
      (member payload "answer").any (fun reference =>
        recordCheck world reference fun answer =>
          decide (field (field answer "result") "entry" = field payload "entry" ∧
            textAt (field (field answer "result") "verification") "status" =
              "kernel_certificate" ∧
            field payload "offered" = .arr [field entry.payload "archive",
              field (field (field answer "result") "verification") "certificate"])))

def crossRecord (hash : Hash) (state : State) (world : World) (kind : Kind)
    (payload : Value) : Bool :=
  match kind with
  | .entryRevision => recordCheck world (field payload "admission") fun receipt =>
      decide (field receipt "entry" = jsonObject [
        ("id", field payload "id"), ("revision", field payload "revision")] ∧
        textAt receipt "caller_id" = textAt payload "caller_id" ∧
        numberAt receipt "at_ms" = numberAt payload "admitted_ms") &&
      ["subject", "targets", "archive", "unpacked_bytes"].all (fun name =>
        decide (field (field receipt "binding") name = field payload name))
  | .rowOrigin => recordCheck world (field payload "request") fun audit =>
      decide (textAt audit "caller_id" = textAt payload "caller_id" ∧
        textAt audit "route" =
          (if textAt payload "origin" = "request" then "request" else "lookup"))
  | .rowRevision => recordCheck world (field payload "origin") fun origin =>
      decide (textAt origin "id" = textAt payload "id" ∧
        textAt origin "caller_id" = textAt payload "caller_id" ∧
        numberAt origin "created_ms" ≤ numberAt payload "updated_ms" ∧
        (textAt origin "origin" = "request" →
          numberAt payload "count" = 1 ∧ ¬ present payload "resolved")) &&
      (member payload "resolved").all (fun resolved =>
        recordCheck world (field resolved "request") fun audit =>
          decide (textAt audit "caller_id" = textAt payload "caller_id" ∧
            textAt audit "route" = "resolve"))
  | .requestRecord => (member payload "content").all (fun ref =>
      recordCheck world ref fun content => decide (
        textAt content "caller_id" = textAt payload "caller_id" ∧
        textAt content "route" = textAt payload "route"))
  | .answer => recordCheck world (field payload "request") fun audit =>
      decide (textAt audit "caller_id" = textAt payload "caller_id" ∧
        textAt audit "route" = textAt (field payload "result") "operation") &&
      (if textAt (field payload "result") "operation" = "check" then
        recordCheck world (field audit "content") fun content =>
          decide (field content "body" = field (field payload "result") "input")
       else true)
  | .verificationProfile => (profileRaw? hash world payload).isSome
  | .evidence => recordCheck world (field payload "profile") fun profile =>
      match profileRaw? hash world profile with
      | none => false
      | some raw => recordCheck world (field payload "challenge") fun challenge =>
          decide (textAt challenge "caller_id" = textAt payload "caller_id" ∧
            (arrayAt payload "kernels").map (fun run => textAt run "name") =
              (arrayAt raw "kernels").map (fun kernel => textAt kernel "name"))
  | .admissionReceipt =>
      match historyItems? state world (field payload "evidence")
          (.evidence ⟨textAt (field payload "entry") "id",
            numberAt (field payload "entry") "revision"⟩) with
      | none => false
      | some evidence => decide (evidence ≠ []) &&
          relatedLists (fun ref target => recordCheck world ref fun report =>
            decide (field report "target" = target ∧
              field report "entry" = field payload "entry" ∧
              field report "challenge" = field payload "challenge" ∧
              field report "profile" = field payload "profile" ∧
              textAt report "caller_id" = textAt payload "caller_id")) evidence
            (arrayAt (field payload "binding") "targets")
  | .deliveryReceipt => recordCheck world (field payload "request") fun audit =>
      ["caller_id", "principal", "credential_id", "scope", "policy"].all (fun name =>
        decide (field audit name = field payload name)) &&
      (member payload "answer").all (fun ref => recordCheck world ref fun answer =>
        decide (field answer "request" = field payload "request" ∧
          textAt answer "caller_id" = textAt payload "caller_id")) &&
      deliveryBinding state world payload
  | _ => true

def meaning (state : State) (address : AddressMap) (world : World) (logical : LogicalRef)
    (ref : AnyRecordRef) (payload : Value) : Bool :=
  if ¬ (ref = address logical ∧ world.records ref = some payload) then false
  else match logical with
  | .entry identity => decide (ref.kind = .entryRevision) && state.entries.any (fun entry =>
      decide (entry.identity = identity ∧ payload = entry.payload ∧
        field payload "admission" = refValue (address (.admission identity))))
  | .origin caller id => decide (ref.kind = .rowOrigin) && state.origins.any (fun origin =>
      decide (origin.caller = caller ∧ origin.id = id ∧ payload = originValue address origin))
  | .row caller id revision => decide (ref.kind = .rowRevision) && state.revisions.any (fun row =>
      decide (row.caller = caller ∧ row.id = id ∧ row.revision = revision ∧
        payload = rowValue address (field payload "attempts") row) &&
      (match historyItems? state world (field payload "attempts") (.attempts caller id) with
       | none => false
       | some items =>
          let expected := row.attempts.map (attemptValue caller id)
          relatedLists (fun item event => recordCheck world item fun stored =>
            decide (stored = event)) items expected))
  | .audit ordinal => decide (ref.kind = .requestRecord) && state.audits.any (fun audit =>
      decide (audit.ordinal = ordinal) &&
      (match objectRefOf (field payload "content") with
       | some (.record content) => decide (content.kind = .requestContent ∧
          world.records content = some audit.context.content ∧ payload = auditValue content audit)
       | _ => false))
  | .answer caller id => decide (ref.kind = .answer) && state.answers.any (fun answer =>
      decide (answer.caller = caller ∧ answer.id = id ∧ payload = answerValue address answer))
  | .admission identity => decide (ref.kind = .admissionReceipt) &&
      state.admissions.any (fun item => decide (item.1 = identity ∧ item.2 = payload))
  | .delivery operation => decide (ref.kind = .deliveryReceipt) &&
      state.deliveries.any (fun item => decide (item.1 = operation ∧ item.2 = payload))
  | .descriptor original => decide (ref = original ∧ ref ∈ state.descriptors) &&
      textAt payload "caller_id" == state.founder

def deliveryAnswer (state : State) (address : AddressMap) (delivery : Value)
    (answer : Answer) : Bool :=
  (member delivery "answer").all (fun declared =>
    decide (declared = refValue (address (.answer answer.caller answer.id)))) &&
  (match answer.result with
   | .lookup _ none => false
   | .lookup _ (some identity) => decide (field delivery "entry" = entryValue identity) &&
       (entryAt state identity).any (fun entry =>
          decide (field delivery "offered" = .arr [field entry.payload "archive"]))
   | .check identity _ _ _ _ _ verification =>
       decide (field delivery "entry" = entryValue identity) &&
       (entryAt state identity).any (fun entry => match verification with
          | .certificate ref => decide (
              field delivery "answer" = refValue (address (.answer answer.caller answer.id)) ∧
              field delivery "offered" = .arr [field entry.payload "archive", blobValue ref])
          | _ => decide (field delivery "offered" = .arr [field entry.payload "archive"])))

def deliveryEventsExact (state : State) (address : AddressMap) : Bool :=
  state.authority.all fun event => state.deliveries.all fun delivery =>
    if (.delivery delivery.1) ∈ event.roots then
      state.audits.all (fun audit => if (.audit audit.ordinal) ∈ event.roots then
        decide (field delivery.2 "request" = refValue (address (.audit audit.ordinal)))
        else true) &&
      state.answers.all (fun answer => if (.answer answer.caller answer.id) ∈ event.roots then
        deliveryAnswer state address delivery.2 answer else true)
    else true

def deliveryEventsExactFast (state : State) (address : AddressMap) : Bool :=
  state.authority.all fun event => state.deliveries.all fun delivery =>
    if rootsHaveDelivery event.roots delivery.1 then
      state.audits.all (fun audit => if rootsHaveAudit event.roots audit.ordinal then
        decide (field delivery.2 "request" = refValue (address (.audit audit.ordinal)))
        else true) &&
      state.answers.all (fun answer => if rootsHaveAnswer event.roots answer.caller answer.id then
        deliveryAnswer state address delivery.2 answer else true)
    else true

@[csimp] theorem deliveryEventsExact_eq_fast : @deliveryEventsExact = @deliveryEventsExactFast := by
  funext state address
  simp only [deliveryEventsExact, deliveryEventsExactFast, ← rootsHaveDelivery_iff,
    ← rootsHaveAudit_iff, ← rootsHaveAnswer_iff]

/-- Store walks SW-K7: `deliveryAnswer` without its `entryAt` scan (the offered archive/certificate
join). Called only by `deliveryEventsStep` inside the shipped construction check, where the earlier
P17 cross check of the NEW command value + the NEW answer's meaning imply that join
(`FvapiProof.Store.K7Step`). -/
def deliveryAnswerStep (address : AddressMap) (delivery : Value) (answer : Answer) : Bool :=
  (member delivery "answer").all (fun declared =>
    decide (declared = refValue (address (.answer answer.caller answer.id)))) &&
  (match answer.result with
   | .lookup _ none => false
   | .lookup _ (some identity) => decide (field delivery "entry" = entryValue identity)
   | .check identity _ _ _ _ _ verification =>
       decide (field delivery "entry" = entryValue identity) &&
       (match verification with
        | .certificate _ => decide (
            field delivery "answer" = refValue (address (.answer answer.caller answer.id)))
        | _ => true))

/-- Store walks SW-K7: `deliveryEventsExact` over one serial step's NEW suffixes — events,
deliveries, audits + answers past `before`'s O(1) lengths; a committed pair is never re-read. -/
def deliveryEventsStep (before proposal : State) (address : AddressMap) : Bool :=
  let deliveries := proposal.deliveries.drop before.deliveries.length
  let audits := proposal.audits.drop before.audits.length
  let answers := proposal.answers.drop before.answers.length
  (proposal.authority.drop before.authority.length).all fun event => deliveries.all fun delivery =>
    if rootsHaveDelivery event.roots delivery.1 then
      audits.all (fun audit => if rootsHaveAudit event.roots audit.ordinal then
        decide (field delivery.2 "request" = refValue (address (.audit audit.ordinal)))
        else true) &&
      answers.all (fun answer => if rootsHaveAnswer event.roots answer.caller answer.id then
        deliveryAnswerStep address delivery.2 answer else true)
    else true

end Fvapi.Store
