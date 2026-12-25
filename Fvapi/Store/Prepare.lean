import Fvapi.Store.Candidates
import Fvapi.Store.GenIndex
import Fvapi.Store.GraphBy

namespace Fvapi.Store

open Fvapi.Json

abbrev HeadReader := State → World → Value → Stream → Option Head

def headValue (head : Head) : Value :=
  .object ([("count", .int head.count), ("blocks", .int head.blocks)] ++
    head.root.toList.flatMap (fun root =>
      [("root", refValue root.ref.erase), ("level", .int root.level)]))

private def writeDirectory (founder : String) (hash : Hash) : Nat → CandidateData → Directory →
    Except ReadError CandidateData
  | 0, _, _ => .error (.corrupt .graph)
  | fuel + 1, data, directory => do
    let data ← match directory with
      | .leaf _ _ _ _ => pure data
      | .branch _ _ _ _ _ children =>
        children.foldlM (fun data child => writeDirectory founder hash fuel data child) data
    let payload := Value.object [("caller_id", .str founder),
      ("stream", streamValue directory.stream), ("level", .int directory.level),
      ("first", .int directory.range.first), ("last", .int directory.range.last),
      ("count", .int directory.range.count), ("blocks", .int directory.blocks),
      ("children", .arr directory.childrenValue)]
    let (data, reference) ← data.putRecord hash .historyNode payload
    if reference ≠ directory.ref.erase then throw (.corrupt .graph)
    return data

def prepareDirectory (founder : String) (hash : Hash) (data : CandidateData)
    (directory : Directory) : Except ReadError CandidateData :=
  writeDirectory founder hash 6 data directory

/-- Store walks SW-N4: `writeDirectory` restricted to the right spine. After a one-block append
(`appendBlock`) every non-last child of a spine node is a subtree the append kept from the old
directory (`children.dropLast`, an unchanged full last child beside its new sibling, or the whole
old root under a grown root), so with the old directory stored the skipped writes are no-ops. -/
private def writeSpine (founder : String) (hash : Hash) : Nat → CandidateData → Directory →
    Except ReadError CandidateData
  | 0, _, _ => .error (.corrupt .graph)
  | fuel + 1, data, directory => do
    let data ← match directory with
      | .leaf _ _ _ _ => pure data
      | .branch _ _ _ _ _ children => match children.getLast? with
        | none => pure data
        | some last => writeSpine founder hash fuel data last
    let payload := Value.object [("caller_id", .str founder),
      ("stream", streamValue directory.stream), ("level", .int directory.level),
      ("first", .int directory.range.first), ("last", .int directory.range.last),
      ("count", .int directory.range.count), ("blocks", .int directory.blocks),
      ("children", .arr directory.childrenValue)]
    let (data, reference) ← data.putRecord hash .historyNode payload
    if reference ≠ directory.ref.erase then throw (.corrupt .graph)
    return data

def prepareSpine (founder : String) (hash : Hash) (data : CandidateData)
    (directory : Directory) : Except ReadError CandidateData :=
  writeSpine founder hash 6 data directory

private def attemptHead (readHead : HeadReader) (founder : String) (hash : Hash)
    (before next : State) (data : CandidateData) (row : Row) :
    Except ReadError (CandidateData × Value) := do
  let old := latestRow before row.caller row.id
  let oldCount := (old.map fun row => row.attempts.length).getD 0
  let stream := Stream.attempts row.caller row.id
  let oldHead ← match old with
    | none => pure (Head.mk stream 0 0 none)
    | some old =>
      if old.attempts.isEmpty then pure (Head.mk stream 0 0 none)
      else do
        let reference := data.address (.row old.caller old.id old.revision)
        let payload ← match data.world.records reference with
          | none => throw (.corrupt .graph)
          | some payload => pure payload
        match readHead before data.world (field payload "attempts") stream with
        | none => throw (.corrupt .graph)
        | some head => pure head
  let generation ← match introducedGeneration next (.row row.caller row.id row.revision) with
    | none => throw (.corrupt .graph)
    | some generation => pure generation
  let mut data := data
  let mut head := oldHead
  for attempt in row.attempts.drop oldCount do
    let (withFact, fact) ← data.putRecord hash .rowAttempt (attemptValue row.caller row.id attempt)
    let (withSegment, segment) ← withFact.putRecord hash .segment (.object [
      ("caller_id", .str founder), ("stream", streamValue stream),
      ("generation", .int generation), ("first", .int attempt.event),
      ("last", .int attempt.event), ("count", .int 1), ("items", .arr [refValue fact])])
    let appended ← match appendDirectory founder head [⟨stream,
        ⟨attempt.event, attempt.event, 1⟩, segment⟩] with
      | .error _ => throw (.corrupt .graph)
      | .ok appendedHead => pure appendedHead
    let withDirectory ← match appended.root with
      | none => throw (.corrupt .graph)
      | some root => writeDirectory founder hash 6 withSegment root
    data := withDirectory
    head := appended
  return (data, headValue head)

/-- Whole immutable constructors; the public decision rechecks bytes, closure and every join. -/
def prepareRecords (readHead : HeadReader) (founder : String) (hash : Hash)
    (before : State) (base : CandidateData) (next : State) (_result : Result) :
    Except ReadError CandidateData := do
  let mut data := base
  for audit in next.audits.drop before.audits.length do
    let (withContent, content) ← data.putRecord hash .requestContent audit.context.content
    let (withAudit, reference) ← withContent.putRecord hash .requestRecord
      (auditValue content audit)
    data ← withAudit.bind (.audit audit.ordinal) reference
  for origin in next.origins.drop before.origins.length do
    let (withOrigin, reference) ← data.putRecord hash .rowOrigin (originValue data.address origin)
    data ← withOrigin.bind (.origin origin.caller origin.id) reference
  for row in next.revisions.drop before.revisions.length do
    let (withAttempts, attempts) ← attemptHead readHead founder hash before next data row
    let (withRow, reference) ← withAttempts.putRecord hash .rowRevision
      (rowValue withAttempts.address attempts row)
    data ← withRow.bind (.row row.caller row.id row.revision) reference
  for answer in next.answers.drop before.answers.length do
    let (withAnswer, reference) ← data.putRecord hash .answer (answerValue data.address answer)
    data ← withAnswer.bind (.answer answer.caller answer.id) reference
  for (entry, payload) in next.admissions.drop before.admissions.length do
    let (withReceipt, reference) ← data.putRecord hash .admissionReceipt payload
    data ← withReceipt.bind (.admission entry) reference
  for entry in next.entries.drop before.entries.length do
    let (withEntry, reference) ← data.putRecord hash .entryRevision entry.payload
    data ← withEntry.bind (.entry entry.identity) reference
  for (operation, payload) in next.deliveries.drop before.deliveries.length do
    let (withReceipt, reference) ← data.putRecord hash .deliveryReceipt payload
    data ← withReceipt.bind (.delivery operation) reference
  for reference in next.descriptors.drop before.descriptors.length do
    data ← data.bind (.descriptor reference) reference
  return data

private def attemptHeadIdx (gens : GenIndex) (rows : RowIndex) (base : State) (founder : String)
    (hash : Hash) (before next : State) (data : CandidateData) (row : Row) :
    Except ReadError (CandidateData × Value) := do
  let old := latestRowIdx rows base before row.caller row.id
  let oldCount := (old.map fun row => row.attempts.length).getD 0
  let stream := Stream.attempts row.caller row.id
  let oldHead ← match old with
    | none => pure (Head.mk stream 0 0 none)
    | some old =>
      if old.attempts.isEmpty then pure (Head.mk stream 0 0 none)
      else do
        let reference := data.address (.row old.caller old.id old.revision)
        let payload ← match data.world.records reference with
          | none => throw (.corrupt .graph)
          | some payload => pure payload
        match historyHeadBy (expectedStreamGenerationIdx gens rows base before) data.world
            (field payload "attempts") stream with
        | none => throw (.corrupt .graph)
        | some head => pure head
  let generation ← match introducedGenerationIdx gens base next
      (.row row.caller row.id row.revision) with
    | none => throw (.corrupt .graph)
    | some generation => pure generation
  let mut data := data
  let mut head := oldHead
  for attempt in row.attempts.drop oldCount do
    let (withFact, fact) ← data.putRecord hash .rowAttempt (attemptValue row.caller row.id attempt)
    let (withSegment, segment) ← withFact.putRecord hash .segment (.object [
      ("caller_id", .str founder), ("stream", streamValue stream),
      ("generation", .int generation), ("first", .int attempt.event),
      ("last", .int attempt.event), ("count", .int 1), ("items", .arr [refValue fact])])
    let appended ← match appendDirectory founder head [⟨stream,
        ⟨attempt.event, attempt.event, 1⟩, segment⟩] with
      | .error _ => throw (.corrupt .graph)
      | .ok appendedHead => pure appendedHead
    let withDirectory ← match appended.root with
      | none => throw (.corrupt .graph)
      | some root => writeDirectory founder hash 6 withSegment root
    data := withDirectory
    head := appended
  return (data, headValue head)

/-- Store walks SW-N6a: `prepareRecords historyHead?` over the batch base's committed indexes. -/
def prepareRecordsIdx (gens : GenIndex) (rows : RowIndex) (base : State) (founder : String)
    (hash : Hash)
    (before : State) (start : CandidateData) (next : State) (_result : Result) :
    Except ReadError CandidateData := do
  let mut data := start
  for audit in next.audits.drop before.audits.length do
    let (withContent, content) ← data.putRecord hash .requestContent audit.context.content
    let (withAudit, reference) ← withContent.putRecord hash .requestRecord
      (auditValue content audit)
    data ← withAudit.bind (.audit audit.ordinal) reference
  for origin in next.origins.drop before.origins.length do
    let (withOrigin, reference) ← data.putRecord hash .rowOrigin (originValue data.address origin)
    data ← withOrigin.bind (.origin origin.caller origin.id) reference
  for row in next.revisions.drop before.revisions.length do
    let (withAttempts, attempts) ← attemptHeadIdx gens rows base founder hash before next data row
    let (withRow, reference) ← withAttempts.putRecord hash .rowRevision
      (rowValue withAttempts.address attempts row)
    data ← withRow.bind (.row row.caller row.id row.revision) reference
  for answer in next.answers.drop before.answers.length do
    let (withAnswer, reference) ← data.putRecord hash .answer (answerValue data.address answer)
    data ← withAnswer.bind (.answer answer.caller answer.id) reference
  for (entry, payload) in next.admissions.drop before.admissions.length do
    let (withReceipt, reference) ← data.putRecord hash .admissionReceipt payload
    data ← withReceipt.bind (.admission entry) reference
  for entry in next.entries.drop before.entries.length do
    let (withEntry, reference) ← data.putRecord hash .entryRevision entry.payload
    data ← withEntry.bind (.entry entry.identity) reference
  for (operation, payload) in next.deliveries.drop before.deliveries.length do
    let (withReceipt, reference) ← data.putRecord hash .deliveryReceipt payload
    data ← withReceipt.bind (.delivery operation) reference
  for reference in next.descriptors.drop before.descriptors.length do
    data ← data.bind (.descriptor reference) reference
  return data

/-- Store walks SW-A3: `attemptHeadIdx` over the old row (`latest`), the old attempt head's
generation oracle (`oldGen`) and the NEW revision's generation (`newGen`). -/
private def attemptHeadBy (latest : String → String → Option Row) (oldGen : GenOracle)
    (newGen : LogicalRef → Option Nat) (founder : String) (hash : Hash) (data : CandidateData)
    (row : Row) : Except ReadError (CandidateData × Value) := do
  let old := latest row.caller row.id
  let oldCount := (old.map fun row => row.attempts.length).getD 0
  let stream := Stream.attempts row.caller row.id
  let oldHead ← match old with
    | none => pure (Head.mk stream 0 0 none)
    | some old =>
      if old.attempts.isEmpty then pure (Head.mk stream 0 0 none)
      else do
        let reference := data.address (.row old.caller old.id old.revision)
        let payload ← match data.world.records reference with
          | none => throw (.corrupt .graph)
          | some payload => pure payload
        match historyHeadBy oldGen data.world (field payload "attempts") stream with
        | none => throw (.corrupt .graph)
        | some head => pure head
  let generation ← match newGen (.row row.caller row.id row.revision) with
    | none => throw (.corrupt .graph)
    | some generation => pure generation
  let mut data := data
  let mut head := oldHead
  for attempt in row.attempts.drop oldCount do
    let (withFact, fact) ← data.putRecord hash .rowAttempt (attemptValue row.caller row.id attempt)
    let (withSegment, segment) ← withFact.putRecord hash .segment (.object [
      ("caller_id", .str founder), ("stream", streamValue stream),
      ("generation", .int generation), ("first", .int attempt.event),
      ("last", .int attempt.event), ("count", .int 1), ("items", .arr [refValue fact])])
    let appended ← match appendDirectory founder head [⟨stream,
        ⟨attempt.event, attempt.event, 1⟩, segment⟩] with
      | .error _ => throw (.corrupt .graph)
      | .ok appendedHead => pure appendedHead
    let withDirectory ← match appended.root with
      | none => throw (.corrupt .graph)
      | some root => writeDirectory founder hash 6 withSegment root
    data := withDirectory
    head := appended
  return (data, headValue head)

/-- Store walks SW-A3: `prepareRecordsIdx` over the three lookups, each read at its state
(`latest` + `oldGen` at `before`, `newGen` at `next`); = `prepareRecordsIdx gens rows base` at the
N6a lookups (`latestRowIdx rows base`, `expectedStreamGenerationIdx gens rows base`,
`introducedGenerationIdx gens base`) by unfolding. -/
def prepareRecordsBy (latest : State → String → String → Option Row) (oldGen : State → GenOracle)
    (newGen : State → LogicalRef → Option Nat) (founder : String) (hash : Hash)
    (before : State) (start : CandidateData) (next : State) (_result : Result) :
    Except ReadError CandidateData := do
  let mut data := start
  for audit in next.audits.drop before.audits.length do
    let (withContent, content) ← data.putRecord hash .requestContent audit.context.content
    let (withAudit, reference) ← withContent.putRecord hash .requestRecord
      (auditValue content audit)
    data ← withAudit.bind (.audit audit.ordinal) reference
  for origin in next.origins.drop before.origins.length do
    let (withOrigin, reference) ← data.putRecord hash .rowOrigin (originValue data.address origin)
    data ← withOrigin.bind (.origin origin.caller origin.id) reference
  for row in next.revisions.drop before.revisions.length do
    let (withAttempts, attempts) ←
      attemptHeadBy (latest before) (oldGen before) (newGen next) founder hash data row
    let (withRow, reference) ← withAttempts.putRecord hash .rowRevision
      (rowValue withAttempts.address attempts row)
    data ← withRow.bind (.row row.caller row.id row.revision) reference
  for answer in next.answers.drop before.answers.length do
    let (withAnswer, reference) ← data.putRecord hash .answer (answerValue data.address answer)
    data ← withAnswer.bind (.answer answer.caller answer.id) reference
  for (entry, payload) in next.admissions.drop before.admissions.length do
    let (withReceipt, reference) ← data.putRecord hash .admissionReceipt payload
    data ← withReceipt.bind (.admission entry) reference
  for entry in next.entries.drop before.entries.length do
    let (withEntry, reference) ← data.putRecord hash .entryRevision entry.payload
    data ← withEntry.bind (.entry entry.identity) reference
  for (operation, payload) in next.deliveries.drop before.deliveries.length do
    let (withReceipt, reference) ← data.putRecord hash .deliveryReceipt payload
    data ← withReceipt.bind (.delivery operation) reference
  for reference in next.descriptors.drop before.descriptors.length do
    data ← data.bind (.descriptor reference) reference
  return data

/-- Store walks SW-A7: `prepareRecordsBy` with the NEW rows' `attempt_count` from `count` (read at
`before`); = `prepareRecordsBy` at `fun _ r => attemptCount r.attempts`, by unfolding. -/
def prepareRecordsCountBy (latest : State → String → String → Option Row)
    (oldGen : State → GenOracle) (newGen : State → LogicalRef → Option Nat)
    (count : State → Row → Nat) (founder : String) (hash : Hash)
    (before : State) (start : CandidateData) (next : State) (_result : Result) :
    Except ReadError CandidateData := do
  let mut data := start
  for audit in next.audits.drop before.audits.length do
    let (withContent, content) ← data.putRecord hash .requestContent audit.context.content
    let (withAudit, reference) ← withContent.putRecord hash .requestRecord
      (auditValue content audit)
    data ← withAudit.bind (.audit audit.ordinal) reference
  for origin in next.origins.drop before.origins.length do
    let (withOrigin, reference) ← data.putRecord hash .rowOrigin (originValue data.address origin)
    data ← withOrigin.bind (.origin origin.caller origin.id) reference
  for row in next.revisions.drop before.revisions.length do
    let (withAttempts, attempts) ←
      attemptHeadBy (latest before) (oldGen before) (newGen next) founder hash data row
    let (withRow, reference) ← withAttempts.putRecord hash .rowRevision
      (rowValueWith withAttempts.address attempts row (count before row))
    data ← withRow.bind (.row row.caller row.id row.revision) reference
  for answer in next.answers.drop before.answers.length do
    let (withAnswer, reference) ← data.putRecord hash .answer (answerValue data.address answer)
    data ← withAnswer.bind (.answer answer.caller answer.id) reference
  for (entry, payload) in next.admissions.drop before.admissions.length do
    let (withReceipt, reference) ← data.putRecord hash .admissionReceipt payload
    data ← withReceipt.bind (.admission entry) reference
  for entry in next.entries.drop before.entries.length do
    let (withEntry, reference) ← data.putRecord hash .entryRevision entry.payload
    data ← withEntry.bind (.entry entry.identity) reference
  for (operation, payload) in next.deliveries.drop before.deliveries.length do
    let (withReceipt, reference) ← data.putRecord hash .deliveryReceipt payload
    data ← withReceipt.bind (.delivery operation) reference
  for reference in next.descriptors.drop before.descriptors.length do
    data ← data.bind (.descriptor reference) reference
  return data

end Fvapi.Store
