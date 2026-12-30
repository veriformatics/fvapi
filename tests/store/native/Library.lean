import tests.store.native.Commands

/-! A library's commands, each with the objects it brings: `provisions` first, then admissions, then
what an entry answers. -/
namespace tests.store.native

open Fvapi.Json Fvapi.Store

/-- An entry that was admitted. -/
structure Shelved where
  id : String
  revision : Nat
  targets : List Value
  artifact : String
  archive : Value
  deriving Inhabited

/-- As its revision's record says. -/
def Shelved.of (payload : Value) : Shelved := {
  id := textAt payload "id", revision := numberAt payload "revision"
  targets := arrayAt payload "targets"
  artifact := textAt (field payload "subject") "artifact_sha256"
  archive := field payload "archive" }

def Shelved.identity (entry : Shelved) : Value := entryValue ⟨entry.id, entry.revision⟩

/-- The `spec_id` of its first target. -/
def Shelved.spec (entry : Shelved) : Value := field (entry.targets.headD .null) "spec_id"

private def terms : Value := .str "provisional: internal evaluation only"

/-- What a submission brings, the latest first. -/
private abbrev Making := StateM (List Session.Source)

private def brings (bytes : ByteArray) : Making Value := do
  modify (.blob bytes :: ·)
  return blobOf bytes

private def says (text : String) : Making Value := brings text.toUTF8

private def typed (format : String) (bytes : ByteArray) : Making Value :=
  return .object [("format", .str format), ("version", .int 1), ("blob", ← brings bytes)]

private def recordOf (kind : Kind) (bytes : ByteArray) : Value :=
  refValue ⟨kind, sha256 bytes, bytes.size⟩

private def records (kind : Kind) (payload : List (String × Value)) : Making Value := do
  let bytes := encodeRecord kind (.object payload)
  modify (.record kind bytes :: ·)
  return recordOf kind bytes

private def profile : Making Value := do
  let binary ← says "synthetic binary"
  let runtime ← says "synthetic runtime"
  let executable ← says "synthetic comparator"
  let source ← says "synthetic comparator source"
  let names := Value.arr [.str "A", .str "B"]
  let raw := [("version", Value.int 2), ("runtime", .object [("sha256", field runtime "sha256")]),
    ("kernels", .arr [.object [("name", .str "leanchecker")]]),
    ("comparator", .object [("sha256", field executable "sha256"),
      ("source_sha256", field source "sha256"), ("targets", names)])]
  let id := Value.str ("sha256:" ++ (sha256 (Fvapi.Json.print (.object raw))).hex)
  let comparator := [("label", Value.str "comparator"), ("executable", executable),
    ("source", source)]
  let build := [("label", Value.str "build"), ("binary", binary)]
  let identity := "fvapi.execution-identity.v1"
  let compared := "fvapi.comparator-targets.v1"
  records .verificationProfile [("caller_id", .str founder), ("profile_id", id),
    ("profile", ← typed "fvapi.verification-profile"
      (Fvapi.Json.print (.object (("id", id) :: raw)))),
    ("execution", ← typed identity (Fvapi.Json.print (.object [("format", .str identity),
      ("version", .int 1), ("profile_id", id), ("build", .object build), ("runtime", runtime),
      ("comparator", .object (comparator ++ [("targets", names)]))]))),
    ("build", .object (build ++ [("runtime", runtime)])),
    ("comparator", .object (comparator ++ [("targets", ← typed compared
      (Fvapi.Json.print (.object [("format", .str compared), ("version", .int 1),
        ("targets", names)])))])),
    ("recorded_ms", .int 0)]

private def challenge (text : String := "synthetic challenge") : Making Value := do
  let source ← says "synthetic challenge source"
  records .challenge [("caller_id", .str founder), ("format", .str "fvapi.challenge.v1"),
    ("version", .int 1), ("challenge", ← says text), ("expected_source", source),
    ("snapshot_sha256", field source "sha256"), ("provenance", .str "founder_provisioned"),
    ("provisioned_ms", .int 0)]

private def profileRef : Value := (profile.run []).1
private def challengeRef : Value := (challenge.run []).1

private def provided (making : Making Value) : Submission :=
  let (reference, sources) := making.run []
  ⟨"", sources.reverse, .object [("type", .str "provision"), ("caller_id", .str founder),
    ("record", reference)]⟩

/-- Every admission names these two. -/
def provisions : List Submission := [provided profile, provided challenge]

/-- A challenge of its own. -/
def provision (text : String) : Submission := provided (challenge text)

private def place (n : Nat) : String :=
  let text := toString n
  String.ofList (List.replicate (3 - text.length) '0') ++ text

/-- Revision `revision` of an entry with `count` targets, taken on at `now` by a run that makes
`generation`; `name` = the module + the declaration of each target, `artifact` = what it is about;
the row it closes: its id, its revision, the attempt that ends there; `code` = its functions' code
(E-A86). -/
def admit (tag id : String) (revision count now generation : Nat)
    (archive : Option ByteArray := none) (closes : Option (String × Nat × Attempt) := none)
    (name : String := "Synthetic") (artifact : Option String := none)
    (code : Option Value := none) : Submission × Shelved :=
  let identity := entryValue ⟨id, revision⟩
  let specs := (List.range count).map fun n => s!"{id}.{place n}"
  let targets := specs.map fun spec => Value.object [("spec_id", .str spec),
    ("statement_digest", .str ("sd1:" ++ (sha256 spec.toUTF8).hex)), ("module", .str name),
    ("declaration", .str name)]
  let artifact := artifact.getD (sha256 s!"artifact of {id} {revision}".toUTF8).hex
  let ((entry, receipt, archive), sources) := StateT.run (s := []) (m := Id) do
    let archive ← brings (archive.getD s!"archive of {id} {revision}".toUTF8)
    let exported ← says s!"export of {id}"
    let settings ← typed "fvapi.comparator-config.v1" "{}".toUTF8
    let allowed ← typed "fvapi.axiom-allowlist.v1" "[\"propext\"]".toUTF8
    let report ← typed "fvapi.replay-report.v1" s!"report on {id} {revision}".toUTF8
    let evidence ← targets.mapM fun target => records .evidence [("caller_id", .str founder),
      ("entry", identity), ("target", target), ("profile", profileRef),
      ("challenge", challengeRef), ("challenge_export", exported), ("solution_export", exported),
      ("config", settings), ("allowlist", allowed), ("report", report),
      ("kernels", .arr [.object [("name", .str "leanchecker"), ("status", .str "accept"),
        ("wall_ms", .int 0), ("rc", .int 0)]]), ("at_ms", .int 0)]
    let range := [("first", Value.int 1), ("last", .int count), ("count", .int count)]
    let stream := [("caller_id", Value.str founder),
      ("stream", streamValue (.evidence ⟨id, revision⟩))]
    let segment ← records .segment
      (stream ++ range ++ [("generation", .int generation), ("items", .arr evidence)])
    let root ← records .historyNode (stream ++ range ++ [("level", .int 0), ("blocks", .int 1),
      ("children", .arr [.object (range ++ [("blocks", .int 1), ("object", segment)])])])
    let subject := Value.object [("name", .str id), ("artifact_sha256", .str artifact)]
    let bound := [("subject", subject), ("targets", .arr targets), ("archive", archive),
      ("unpacked_bytes", .int 1)]
    let receipt ← records .admissionReceipt [("caller_id", .str founder), ("entry", identity),
      ("binding", .object bound), ("challenge", challengeRef), ("profile", profileRef),
      ("evidence", .object [("count", .int count), ("blocks", .int 1), ("level", .int 0),
        ("root", root)]), ("at_ms", .int now)]
    let entry ← records .entryRevision (bound ++ [("caller_id", .str founder), ("id", .str id),
      ("revision", .int revision), ("title", .str id), ("entry_kind", .str "checker"),
      ("claim", .str "a synthetic claim"), ("checker", .object [
        ("spec_id", .str (specs.headD "")), ("declaration", .str "check"),
        ("coverage", .str "full")]), ("toolchain", .str "lean-4.35.0"),
      ("licence_spdx", .str "Apache-2.0"), ("terms", terms), ("admission", receipt),
      ("admitted_ms", .int now)] ++ code.toList.map (("code", ·)))
    return (entry, receipt, archive)
  let (own, context) := context tag "admit" (Fvapi.Json.print (.object [("package",
    .object [("sha256", field archive "sha256"), ("path", .str "/synthetic/package")])]))
  let (ends, closing) : List Session.Source × List (String × Value) := match closes with
    | none => ([], [])
    | some (row, last, next) =>
      let bytes := encodeRecord .rowAttempt (attemptValue founder row next)
      ([.record .rowAttempt bytes], [("row", .object [("id", .str row),
        ("expected_revision", .int last)]), ("attempt", recordOf .rowAttempt bytes)])
  (⟨tag, own ++ sources.reverse ++ ends, .object ([("type", .str "admit"), ("context", context),
    ("entry", entry), ("receipt", receipt), ("expected_revision", .int (revision - 1))] ++
    closing)⟩,
    { id, revision, targets, artifact, archive })

/-- The receipt of what is offered with an answer: it names the audit that the store itself writes
of `command` (C02, C04, P17). -/
private def issuance (entry : Shelved) (command : Value) (at_ : Nat) : Making Value :=
  let actor := field (field command "context") "actor"
  records .deliveryReceipt ([("caller_id", .str founder), ("event", .str "reference_issued"),
      ("request", recordOf .requestRecord ((DevCommand.answerAudit command).getD .empty)),
      ("entry", entry.identity), ("offered", .arr [entry.archive]), ("terms", terms),
      ("profile", profileRef), ("at_ms", .int at_)] ++
    ["principal", "credential_id", "scope", "policy"].map fun name => (name, field actor name))

private def answered (tag : String) (sources : List Session.Source) (entry : Shelved)
    (fields : List (String × Value)) : Submission :=
  let (receipt, more) := (issuance entry (.object fields) 0).run []
  ⟨tag, sources ++ more, .object (("issuance", receipt) :: fields)⟩

def hit (tag : String) (state : State) (entry : Shelved)
    (keys : Value := .object [("spec_id", entry.spec)]) : Submission :=
  let (sources, context) := context tag "lookup" (Fvapi.Json.print keys)
  answered tag sources entry ([("type", .str "lookup-hit"), ("context", context), ("keys", keys),
    ("entry", entry.identity)] ++ basisOf state)

/-- What the entry's checker said of `input`. -/
def checked (tag : String) (state : State) (entry : Shelved) (input : ByteArray)
    (accept : Bool := true) : Submission :=
  let spec := (entry.spec.asStr?).getD ""
  let (sources, context) := context tag "check" input (some entry.id)
    s!"spec={spec}&revision={entry.revision}".toUTF8
  let (output, more) := (typed "fvapi.check-output.v1"
    (Fvapi.Json.print (.object [("accept", .bool accept)]))).run []
  answered tag (sources ++ more) entry ([("type", .str "check-answer"), ("context", context),
    ("entry", entry.identity), ("spec_id", entry.spec), ("input", blobOf input),
    ("output", output), ("verdict", .str (if accept then "accept" else "reject")),
    ("coverage", .str "full"), ("verification", .object [("status", .str "compiled_evaluation")])]
    ++ basisOf state)

/-- What an answer on record offers is handed out once more. -/
def issue (answer : Submission) (entry : Shelved) (at_ : Nat) : Submission :=
  let (receipt, sources) := (issuance entry answer.command at_).run []
  ⟨answer.tag, sources, .object [("type", .str "issue-reference"), ("caller_id", .str founder),
    ("receipt", receipt)]⟩

/-- The row's caller takes it on, or gives it up. -/
def attempt (tag row : String) (revision : Nat) (next : Attempt) : Submission :=
  let bytes := encodeRecord .rowAttempt (attemptValue founder row next)
  let (action, state) := if next.state = .active then ("claim", "being_proved")
    else ("release", "queued")
  let update := update tag action state row revision [("attempt", recordOf .rowAttempt bytes)]
  { update with sources := update.sources ++ [.record .rowAttempt bytes] }

end tests.store.native
