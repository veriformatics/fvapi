import Fvapi.Store.GraphChecks
import Fvapi.Store.Graph
import Fvapi.Store.OpeningKeys
import FvapiRef.Store.Graph
import FvapiRef.Store.GraphChecks

namespace StoreGraphSmoke

open Fvapi.Json Fvapi.Store

private def blobRef (bytes : Bytes) : BlobRef := ⟨sha256 bytes, bytes.size⟩

private def recordRef (kind : Kind) (payload : Value) : AnyRecordRef :=
  let bytes := encodeRecord kind payload
  ⟨kind, sha256 bytes, bytes.size⟩

private def cacheOf (records : List (AnyRecordRef × Value)) (blobs : List Bytes) : ReadCache :=
  let objects := records.map (fun (ref, payload) =>
      (objectKey (.record ref), encodeRecord ref.kind payload)) ++
    blobs.map (fun bytes => (objectKey (.blob (blobRef bytes)), bytes))
  objects.map fun (key, bytes) => ⟨key, bytes, .black⟩

private def worldOf (records : List (AnyRecordRef × Value)) (blobs : List Bytes) : World :=
  cacheWorld (cacheOf records blobs)

private def typedBlob (format : String) (bytes : Bytes) : Value := jsonObject [
  ("format", .str format), ("version", .int 1), ("blob", blobValue (blobRef bytes))]

private def expect (name : String) (good : Bool) : IO Unit := do
  unless good do throw (IO.userError s!"store-graph: {name}")

private def historyChecks : IO Unit := do
  let store := "00000000000000000000000000000000"
  let empty := blobRef .empty
  let content := jsonObject [("caller_id", .str "founder"), ("route", .str "request"),
    ("body_mode", .str "json"), ("captures", blobValue empty), ("query", blobValue empty),
    ("body", blobValue (blobRef ⟨#[0, 0xff, 10]⟩))]
  let contentRef := recordRef .requestContent content
  let audit := jsonObject [("caller_id", .str "founder"), ("principal", .str "founder"),
    ("credential_id", .str "key-1"), ("scope", blobValue empty), ("policy", blobValue empty),
    ("route", .str "request"), ("received_ms", .int 0), ("status", .int 202),
    ("outcome", .str "replay"), ("retention", .str "retained"), ("content", refValue contentRef)]
  let auditRef := recordRef .requestRecord audit
  let event : Event := ⟨1, 1, "request-replay", "founder", [.audit 1]⟩
  let state : State := {
    store := store
    founder := "founder"
    generation := 1
    counters := ⟨1, 1, 0, 0, 0⟩
    authority := Hist.ofList [event]
  }
  let address : AddressMap := fun _ => auditRef
  let item := eventValue address event
  let segment := fun generation => jsonObject [
    ("caller_id", .str "founder"), ("stream", streamValue .authority),
    ("generation", .int generation), ("first", .int 1), ("last", .int 1),
    ("count", .int 1), ("items", .arr [item])]
  let segmentRef := recordRef .segment (segment 1)
  let node := fun children first last count blocks level => jsonObject [
    ("caller_id", .str "founder"), ("stream", streamValue .authority),
    ("level", .int level), ("first", .int first), ("last", .int last),
    ("count", .int count), ("blocks", .int blocks), ("children", .arr children)]
  let leaf := node [edgeValue ⟨1, 1, 1⟩ 1 segmentRef] 1 1 1 1 0
  let leafRef := recordRef .historyNode leaf
  let head := fun ref count blocks level => jsonObject [
    ("count", .int count), ("blocks", .int blocks), ("root", refValue ref), ("level", .int level)]
  let base := [(contentRef, content), (auditRef, audit), (segmentRef, segment 1), (leafRef, leaf)]
  let world := worldOf base [.empty, ⟨#[0, 0xff, 10]⟩]
  match historyItems? state world (head leafRef 1 1 0) .authority with
  | none => throw (IO.userError "store-graph: valid history rejected")
  | some items => expect "history exact items" (decide (items = [item]))
  let some selected := historyHead? state world (head leafRef 1 1 0) .authority
    | throw (IO.userError "store-graph: checked history head rejected")
  expect "checked head summaries" (decide (selected.stream = .authority ∧
    selected.count = 1 ∧ selected.blocks = 1))
  let some directory := selected.root
    | throw (IO.userError "store-graph: checked history directory missing")
  expect "checked head identity" (decide (directory.ref.erase = leafRef ∧ directory.level = 0))
  let emptyHead := jsonObject [("count", .int 0), ("blocks", .int 0)]
  let some selectedEmpty := historyHead? state world emptyHead .authority
    | throw (IO.userError "store-graph: empty checked history rejected")
  expect "checked empty head" (selectedEmpty.root.isNone &&
    decide (selectedEmpty.count = 0 ∧ selectedEmpty.blocks = 0))
  expect "wrong stream" (historyItems? state world (head leafRef 1 1 0) .requests).isNone
  expect "head summary" (historyItems? state world (head leafRef 1 2 0) .authority).isNone
  expect "opaque retained content" (crossRecord sha256 state world .requestRecord audit)
  let foreignContent := jsonObject [("caller_id", .str "foreign"), ("route", .str "request"),
    ("body_mode", .str "json"), ("captures", blobValue empty), ("query", blobValue empty),
    ("body", blobValue (blobRef ⟨#[0, 0xff, 10]⟩))]
  let foreignRef := recordRef .requestContent foreignContent
  let foreignAudit := jsonObject [("caller_id", .str "founder"), ("principal", .str "founder"),
    ("credential_id", .str "key-1"), ("scope", blobValue empty), ("policy", blobValue empty),
    ("route", .str "request"), ("received_ms", .int 0), ("status", .int 202),
    ("outcome", .str "replay"), ("retention", .str "retained"), ("content", refValue foreignRef)]
  expect "foreign content rejected" (!(crossRecord sha256 state
    (worldOf [(foreignRef, foreignContent)] [.empty, ⟨#[0, 0xff, 10]⟩]) .requestRecord
      foreignAudit))
  let gap := node [edgeValue ⟨1, 1, 1⟩ 1 segmentRef, edgeValue ⟨1, 1, 1⟩ 1 segmentRef]
    1 2 2 2 0
  let gapRef := recordRef .historyNode gap
  expect "duplicate range rejected" (historyItems? state
    (worldOf (base ++ [(gapRef, gap)]) [.empty, ⟨#[0, 0xff, 10]⟩])
    (head gapRef 2 2 0) .authority).isNone
  let inflated := node [edgeValue ⟨1, 1, 1⟩ 1 leafRef] 1 1 1 1 1
  let inflatedRef := recordRef .historyNode inflated
  expect "inflated root rejected" (historyItems? state
    (worldOf (base ++ [(inflatedRef, inflated)]) [.empty, ⟨#[0, 0xff, 10]⟩])
    (head inflatedRef 1 1 1) .authority).isNone

private def profileChecks : IO Unit := do
  let build : Bytes := ⟨#[1]⟩
  let runtime : Bytes := ⟨#[2]⟩
  let executable : Bytes := ⟨#[3]⟩
  let source : Bytes := ⟨#[4]⟩
  let alternate : Bytes := ⟨#[5]⟩
  let names : List Value := [.str "A", .str "B"]
  let rawBase := jsonObject [("version", .int 2),
    ("runtime", jsonObject [("sha256", .str (blobRef runtime).digest.hex)]),
    ("comparator", jsonObject [("sha256", .str (blobRef executable).digest.hex),
      ("source_sha256", .str (blobRef source).digest.hex), ("targets", .arr names)]),
    ("kernels", .arr [])]
  let profileId := "sha256:" ++ (sha256 (Fvapi.Json.print rawBase)).hex
  let raw := match rawBase with
    | .obj fields => jsonObject (fields ++ [("id", .str profileId)])
    | _ => .null
  let profileBytes := (Fvapi.Json.print raw)
  let targetBytes := (Fvapi.Json.print (jsonObject [
    ("format", .str "fvapi.comparator-targets.v1"), ("version", .int 1),
    ("targets", .arr names)]))
  let execution := jsonObject [
    ("format", .str "fvapi.execution-identity.v1"), ("version", .int 1),
    ("profile_id", .str profileId),
    ("build", jsonObject [("label", .str "build"), ("binary", blobValue (blobRef build))]),
    ("runtime", blobValue (blobRef runtime)),
    ("comparator", jsonObject [("label", .str "comparator"),
      ("executable", blobValue (blobRef executable)), ("source", blobValue (blobRef source)),
      ("targets", .arr names)])]
  let executionBytes := (Fvapi.Json.print execution)
  let descriptor := fun binary => jsonObject [
    ("caller_id", .str "founder"), ("profile_id", .str profileId),
    ("profile", typedBlob "fvapi.verification-profile" profileBytes),
    ("execution", typedBlob "fvapi.execution-identity.v1" executionBytes),
    ("build", jsonObject [("label", .str "build"), ("binary", blobValue (blobRef binary)),
      ("runtime", blobValue (blobRef runtime))]),
    ("comparator", jsonObject [("label", .str "comparator"),
      ("executable", blobValue (blobRef executable)), ("source", blobValue (blobRef source)),
      ("targets", typedBlob "fvapi.comparator-targets.v1" targetBytes)]),
    ("recorded_ms", .int 0)]
  let world := worldOf [] [build, runtime, executable, source, alternate,
    profileBytes, executionBytes, targetBytes]
  expect "profile shape" (decide (PayloadAdmissible .verificationProfile (descriptor build)))
  match profileRaw? sha256 world (descriptor build) with
  | none => throw (IO.userError "store-graph: captured profile rejected")
  | some actual => expect "profile exact raw" (decide (actual = raw))
  expect "substituted build rejected" (profileRaw? sha256 world (descriptor alternate)).isNone

private def constructionChecks : IO Unit := do
  let challenge : Bytes := ⟨#[1, 2, 3]⟩
  let source : Bytes := ⟨#[4, 5, 6]⟩
  let payload := jsonObject [
    ("caller_id", .str "founder"), ("format", .str "fvapi.challenge-test.v1"),
    ("version", .int 1), ("challenge", blobValue (blobRef challenge)),
    ("expected_source", blobValue (blobRef source)),
    ("snapshot_sha256", .str (blobRef source).digest.hex),
    ("provenance", .str "founder_provisioned"), ("provisioned_ms", .int 0)]
  let ref := recordRef .challenge payload
  let cache := cacheOf [(ref, payload)] [challenge, source]
  let before : State := {
    store := "00000000000000000000000000000000"
    founder := "founder"
    generation := 0
    counters := {}
  }
  let event : Event := ⟨1, 1, "provision", "founder", [.descriptor ref]⟩
  let proposal : State := {
    before with
    counters := ⟨1, 0, 0, 0, 0⟩
    descriptors := Hist.ofList [ref]
    authority := Hist.ofList [event]
  }
  let address : AddressMap := fun logical => match logical with
    | .descriptor ref => ref | _ => ref
  let input : CheckedInput := {
    before := before
    command := .provision "founder" ref
    facts := ⟨0, []⟩
    address := address
    objects := fun key => match cached cache key with
      | none => .missing | some entry => .bytes entry.bytes
  }
  expect "construction positive" (constructionValid sha256 input proposal cache)
  let emptyInput := { input with command := .noop "founder" }
  expect "construction empty" (constructionValid sha256 emptyInput before [])
  let incomplete := cache.filter fun entry =>
    decide (entry.key ≠ objectKey (.blob (blobRef source)))
  expect "construction missing dependency" (!(constructionValid sha256 input proposal incomplete))
  expect "construction missing meaning" (!(constructionValid sha256 input
    { proposal with descriptors := Hist.ofList [] } cache))
  let orphan : CacheEntry := ⟨⟨.record, sha256 ⟨#[0xff]⟩⟩, ⟨#[0xff]⟩, .gray⟩
  expect "orphan distinct" (decide (orphan.key ≠ objectKey (.record ref)))
  expect "construction ignores orphan" (constructionValid sha256 input proposal (cache ++ [orphan]))
  let larger := { ref with bytes := ref.bytes + 1 }
  let largeInput := { input with
    command := .provision "founder" larger
    address := fun _ => larger }
  let largeProposal := { proposal with
    descriptors := Hist.ofList [larger]
    authority := Hist.ofList [⟨1, 1, "provision", "founder", [.descriptor larger]⟩] }
  expect "construction asserted length" (!(constructionValid sha256 largeInput largeProposal cache))

private def deliveryBindingChecks : IO Unit := do
  let archive := blobValue (blobRef ⟨#[20]⟩)
  let certificate := blobValue (blobRef ⟨#[21]⟩)
  let identity : EntryId := ⟨"synthetic.entry", 1⟩
  let terms := "provisional: internal evaluation only"
  let entry : Entry := ⟨identity, jsonObject [("archive", archive), ("terms", .str terms)]⟩
  let state : State := {
    store := "00000000000000000000000000000000"
    founder := "founder"
    generation := 0
    counters := {}
    entries := Hist.ofList [entry]
  }
  let answerRef : AnyRecordRef := ⟨.answer, sha256 ⟨#[22]⟩, 1⟩
  let answer := jsonObject [("result", jsonObject [
    ("entry", entryValue identity), ("verification", jsonObject [
      ("status", .str "kernel_certificate"), ("certificate", certificate)])])]
  -- Isolate the predicate; framed driver tests supply full byte-graph admission evidence.
  let world : World := ⟨fun _ => none, fun _ => some answer⟩
  let receipt := fun (offered : List Value) (withAnswer : Bool) => jsonObject (
    [("entry", entryValue identity), ("terms", .str terms), ("offered", .arr offered)] ++
    if withAnswer then [("answer", refValue answerRef)] else [])
  expect "archive issuance" (deliveryBinding state world (receipt [archive] false))
  expect "certificate issuance" (deliveryBinding state world (receipt [archive, certificate] true))
  expect "certificate required" (!(deliveryBinding state world (receipt [archive] true)))
  expect "archive first" (!(deliveryBinding state world (receipt [certificate, archive] true)))
  expect "certificate identity" (!(deliveryBinding state world
    (receipt [archive, blobValue (blobRef ⟨#[23]⟩)] true)))
  let address : AddressMap := fun _ => answerRef
  let typed : Answer := ⟨"founder", "00000000000000000000000000000000", 1, 0,
    ⟨state.store, 0, 0, 0, 0⟩, .check identity "synthetic.spec" (blobRef ⟨#[24]⟩) (blobRef ⟨#[25]⟩)
      true true (.certificate (blobRef ⟨#[21]⟩))⟩
  expect "paired certificate"
    (deliveryAnswer state address (receipt [archive, certificate] true) typed)
  expect "paired wrong certificate" (!(deliveryAnswer state address
    (receipt [archive, blobValue (blobRef ⟨#[23]⟩)] true) typed))
  let keys : Keys := ⟨some "synthetic.spec", none, none⟩
  let hit := { typed with result := .lookup keys (some identity) }
  let miss := { typed with result := .lookup keys none }
  expect "paired lookup archive" (deliveryAnswer state address (receipt [archive] true) hit)
  expect "lookup miss issues nothing"
    (!(deliveryAnswer state address (receipt [archive] true) miss))
  let event : Event := ⟨1, 1, "check-answer", "founder",
    [.answer typed.caller typed.id, .delivery 1]⟩
  let paired := { state with
    answers := Hist.ofList [typed]
    authority := Hist.ofList [event]
    deliveries := Hist.ofList [(1, receipt [archive, certificate] true)] }
  expect "paired delivery authority" (deliveryEventsExact paired address)
  let wrong := { paired with
    deliveries := Hist.ofList [(1, receipt [archive, blobValue (blobRef ⟨#[23]⟩)] true)] }
  expect "wrong paired authority" (!(deliveryEventsExact wrong address))
  -- E-A87: receipts that name no answer, in the event that holds them: the reference's check, one
  -- step's, an opening's.
  expect "unnamed certificate" (deliveryBinding state world (receipt [archive, certificate] false))
  expect "unnamed, archive first"
    (!(deliveryBinding state world (receipt [certificate, archive] false)))
  expect "unnamed certificate alone" (!(deliveryBinding state world (receipt [certificate] false)))
  let compiled := { typed with
    result := .check identity "synthetic.spec" (blobRef ⟨#[24]⟩) (blobRef ⟨#[25]⟩) true true
      .compiled }
  let other := blobValue (blobRef ⟨#[23]⟩)
  let events : List (String × Option Answer × List Value × Bool) := [
    ("certified", some typed, [archive, certificate], true),
    ("certified, archive alone", some typed, [archive], false),
    ("certified, another certificate", some typed, [archive, other], false),
    ("lookup", some hit, [archive], true), ("lookup, two", some hit, [archive, certificate], false),
    ("compiled", some compiled, [archive], true),
    ("compiled, two", some compiled, [archive, certificate], false),
    ("issued", none, [archive], true), ("issued, two", none, [archive, certificate], false)]
  for (name, told, offered, want) in events do
    let named := told.map fun answer => LogicalRef.answer answer.caller answer.id
    let roots := named.toList ++ [.delivery 1]
    let next := { state with
      answers := Hist.ofList [told.getD typed]
      authority := Hist.ofList [⟨1, 1, "event", "founder", roots⟩]
      deliveries := Hist.ofList [(1, receipt offered false)] }
    expect s!"unnamed receipt, {name}" (deliveryEventsExact next address == want)
    expect s!"unnamed receipt, {name}: step" (deliveryEventsStep state next address == want)
    expect s!"unnamed receipt, {name}: opening"
      ((Opening.StateKeys.of next).deliveriesExact next address == want)

def run : IO Unit := do
  historyChecks
  profileChecks
  constructionChecks
  deliveryBindingChecks
  IO.println "store-graph: history/caller/opaque-content/profile/construction controls passed"

end StoreGraphSmoke
