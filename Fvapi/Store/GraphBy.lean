import Fvapi.Store.Graph
import Fvapi.Store.GenIndex
import Fvapi.Store.CacheIndex

namespace Fvapi.Store

open Fvapi.Json

/-! Store walks SW-N6a: the head-check + construction chain with the per-position generation
lookup as a parameter (`gen` replaces `expectedStreamGeneration state`). At
`gen = expectedStreamGeneration state` each twin is its frozen function; the driver passes the
indexed oracle (`expectedStreamGenerationIdx`). Only `historyItems?`'s two construction callers
(`meaning .row`, `crossRecord .admissionReceipt`) reach a generation; every other arm delegates. -/

abbrev GenOracle := Stream → Nat → Option Nat

def blockGenerationBy (gen : GenOracle) (world : World) (stream : Stream) (block : Block) :
    Bool :=
  if block.stream ≠ stream then false else match world.records block.ref with
  | none => false
  | some payload =>
    if block.ref.kind = .segment then decide (field payload "stream" = streamValue stream) &&
      (List.range block.range.count).all (fun offset =>
        decide (gen stream (block.range.first + offset) = some (numberAt payload "generation")))
    else match stream with
      | .checkpoint index => decide (block.ref.kind = .indexChunk ∧
          textAt payload "index" = indexName index)
      | _ => false

def historyHeadBy (gen : GenOracle) (world : World) (head : Value) (stream : Stream) :
    Option Head :=
  if ¬ HeadLocal head then none
  else if numberAt head "count" = 0 then some ⟨stream, 0, 0, none⟩
  else do
    let ref ← historyRef? (field head "root")
    let directory ← directoryAt? 8 world stream ref
    if rootDirectoryValid directory &&
        decide (field head "root" = refValue directory.ref.erase ∧
          numberAt head "level" = directory.level ∧
          numberAt head "count" = directory.range.count ∧
          numberAt head "blocks" = directory.blocks) &&
        directory.flatten.all (blockGenerationBy gen world stream) then
      some ⟨stream, directory.range.count, directory.blocks, some directory⟩
    else none

def historyItemsBy (gen : GenOracle) (world : World) (head : Value) (stream : Stream) :
    Option (List Value) := do
  let selected ← historyHeadBy gen world head stream
  return selected.root.toList.flatMap fun directory => directory.flatten.flatMap (blockItems world)

def crossRecordBy (gen : GenOracle) (hash : Hash) (state : State) (world : World) (kind : Kind)
    (payload : Value) : Bool :=
  match kind with
  | .admissionReceipt =>
      match historyItemsBy gen world (field payload "evidence")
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
  | _ => crossRecord hash state world kind payload

/-- Store walks SW-A6: `meaningBy` over the serial step's NEW suffixes: each arm's frozen per-item
predicate on the items `proposal` appended past `before` (`Hist.drop` = O(1 + NEW), SW-K8), the same
guard, kind checks and conjunct order; the row arm through SW-A7's exact encoder (`rowValueWith` at
`count row`) + the unchanged attempts-history items check (R15, charged). Equal to `meaningBy gen
proposal …` at every NEW root of a typed step whose NEW rows have `count row = attemptCount
row.attempts` (`FvapiProof.Store.A6Meaning.meaningStep_eq`; the shipped count meets it:
`counted_overlay`); never a committed meaning index. -/
def meaningStep (gen : GenOracle) (before proposal : State) (address : AddressMap) (world : World)
    (count : Row → Nat) (logical : LogicalRef) (ref : AnyRecordRef) (payload : Value) : Bool :=
  if ¬ (ref = address logical ∧ world.records ref = some payload) then false
  else match logical with
  | .entry identity => decide (ref.kind = .entryRevision) &&
      (proposal.entries.drop before.entries.length).any (fun entry =>
        decide (entry.identity = identity ∧ payload = entry.payload ∧
          field payload "admission" = refValue (address (.admission identity))))
  | .origin caller id => decide (ref.kind = .rowOrigin) &&
      (proposal.origins.drop before.origins.length).any (fun origin =>
        decide (origin.caller = caller ∧ origin.id = id ∧ payload = originValue address origin))
  | .row caller id revision => decide (ref.kind = .rowRevision) &&
      (proposal.revisions.drop before.revisions.length).any (fun row =>
        decide (row.caller = caller ∧ row.id = id ∧ row.revision = revision ∧
          payload = rowValueWith address (field payload "attempts") row (count row)) &&
        (match historyItemsBy gen world (field payload "attempts") (.attempts caller id) with
         | none => false
         | some items =>
            let expected := row.attempts.map (attemptValue caller id)
            relatedLists (fun item event => recordCheck world item fun stored =>
              decide (stored = event)) items expected))
  | .audit ordinal => decide (ref.kind = .requestRecord) &&
      (proposal.audits.drop before.audits.length).any (fun audit =>
        decide (audit.ordinal = ordinal) &&
        (match objectRefOf (field payload "content") with
         | some (.record content) => decide (content.kind = .requestContent ∧
            world.records content = some audit.context.content ∧
            payload = auditValue content audit)
         | _ => false))
  | .answer caller id => decide (ref.kind = .answer) &&
      (proposal.answers.drop before.answers.length).any (fun answer =>
        decide (answer.caller = caller ∧ answer.id = id ∧ payload = answerValue address answer))
  | .admission identity => decide (ref.kind = .admissionReceipt) &&
      (proposal.admissions.drop before.admissions.length).any (fun item =>
        decide (item.1 = identity ∧ item.2 = payload))
  | .delivery operation => decide (ref.kind = .deliveryReceipt) &&
      (proposal.deliveries.drop before.deliveries.length).any (fun item =>
        decide (item.1 = operation ∧ item.2 = payload))
  | .descriptor original =>
      decide (ref = original ∧ ref ∈ proposal.descriptors.drop before.descriptors.length) &&
      textAt payload "caller_id" == proposal.founder

def logicalMeaningStep (gen : GenOracle) (before proposal : State) (address : AddressMap)
    (world : World) (count : Row → Nat) (logical : LogicalRef) : Bool :=
  let ref := address logical
  match world.records ref with
  | none => false
  | some payload => meaningStep gen before proposal address world count logical ref payload

end Fvapi.Store
