import Fvapi.Store.DevProtocol
import Fvapi.Store.DevRender

namespace Fvapi.Store.DevReply

open Fvapi.Json

private def errorSchema : Schema := .union [
  .record [required "tag" (atom (.text 1 32))],
  .record [required "tag" (literal "overflow"), required "field" (atom (.text 1 32))],
  .record [required "tag" (literal "busy"), required "resource" (atom (.text 1 32))],
  .record [required "tag" (literal "corrupt"), required "stage" (atom (.text 1 32))],
  .record [required "tag" (literal "unsupported"), required "declaration" (.record [
    required "class" (atom (.text 1 8)),
    required "value" (.union [atom (.text 1 256), atom .number])])],
  .record [required "tag" (literal "unsupported_filesystem"),
    required "profile" (enumeration ["rename-noreplace", "link-unlink"])],
  .record [required "tag" (literal "io"), required "operation" (atom (.text 1 16)),
    required "cause" (atom (.text 1 16)), optional "errno" (atom .number),
    optional "secondary" (.record [required "operation" (atom (.text 1 16)),
      required "errno" (atom .number)])],
  .record [required "tag" (literal "stopped"),
    required "status" (enumeration ["known_not_committed", "indeterminate"])]]

private def recordSnapshotSchema (kind : Kind) : Schema := .record [
  required "record" (refSchema kind), required "payload" (payloadSchema kind)]

private def resultSchema (command : Value) : Schema :=
  let row := required "row" (recordSnapshotSchema .rowRevision)
  let answer := required "answer" (recordSnapshotSchema .answer)
  match textAt command "type" with
  | "request" => .record [required "tag" (enumeration ["created", "replay"]), row]
  | "lookup-miss" => .record [required "tag" (literal "answer"), answer, row]
  | "lookup-hit" | "check-answer" => .record [required "tag" (literal "answer"), answer]
  | "row-update" => .record [required "tag" (literal "updated"), row]
  | "admit" => .record [required "tag" (literal "admitted"), required "entry" entrySchema,
      required "admission" (refSchema .admissionReceipt),
      optional "row" (recordSnapshotSchema .rowRevision)]
  | "issue-reference" => .record [required "tag" (literal "issued"),
      required "receipt" (refSchema .deliveryReceipt)]
  | "semantic-failure" => .record [required "tag" (literal "recorded_failure"),
      required "status" (atom .number), required "outcome" (atom (.text 1 32)),
      required "audit" (refSchema .requestRecord)]
  | "provision" => .record [required "tag" (literal "provisioned"),
      required "record" (.union [refSchema .challenge, refSchema .verificationProfile])]
  | _ => .record [required "tag" (literal "noop")]

private def summarySchema : Schema := .record ([required "store_id" (atom .id128)] ++
  (["generation", "last_operation", "last_request", "last_answer", "last_change_seq",
    "catalog_revision"].map fun key => required key (atom .number)))

private def responseSchema (operation : String) (result : Schema) : Schema := .record [
  required "op" (literal operation), required "decision" (literal "ok"),
  required "result" result, required "blobs" (.array 0 0 .object)]

private def outcomeSchema (command : Value) : Schema := .union [
  .record [required "result" (resultSchema command)], .record [required "error" errorSchema]]

private def settledSchema (command : Value) : Schema :=
  .record [required "ticket" (atom .id128), required "result" (outcomeSchema command)]

/-- Earlier FIFO effects can change a queued row, so reserve the future schema ceiling.
Direct mutations stay behind accepted work. Settlement releases unused headroom and retains
only the exact terminal header charge. -/
def reservation (command : Value) : Nat :=
  let outcome := outcomeSchema command
  max (schemaBound (responseSchema "completion" (.record [required "ticket" (atom .id128),
      required "result" outcome])))
    (schemaBound (responseSchema "drain" (.record [
      required "settled" (.array 1 1 (settledSchema command)), required "snapshot" summarySchema])))

/-- The items of an array + their commas; the brackets stay with the wrapper that holds it. -/
private def itemsBound (items : List Schema) : Nat :=
  (items.map schemaBound).sum + (items.length - 1)

private def refusalBound (operation : String) : Nat := schemaBound (.record [
  required "op" (literal operation), required "decision" (literal "error"),
  required "error" errorSchema, required "blobs" (.array 0 0 .object)])

/-- E-A66 `Ubatch`: the longest normal header a native batch of `commands` can end with, whatever
the kernel answers: every command's longest outcome, one effect each at most, one snapshot, or the
whole batch refused. Read before the first demand; no reply limit enters it. -/
def batchCeiling (commands : List Value) : Nat :=
  max (refusalBound "batch") (schemaBound (responseSchema "batch" (.record [
      required "results" (.array 0 0 .object), required "snapshot" summarySchema,
      required "effects" (.array 0 0 .object)])) +
    itemsBound (commands.map outcomeSchema) + itemsBound (commands.map fun _ => effectSchema))

private def drainBound : Nat := schemaBound (responseSchema "drain" (.record [
  required "settled" (.array 0 0 .object), required "snapshot" summarySchema]))

/-- The same for a drain that settles tickets of these commands in this order. -/
def drainCeiling (commands : List Value) : Nat :=
  max (refusalBound "drain") (drainBound + itemsBound (commands.map settledSchema))

/-- How many leading `tickets` (command, reserved reply bytes) one drain takes when its answers are
bounded, not forecast: the most whose ceiling fits a frame + what `used` leaves of `limit` once
their own reservations are given back. One pass: `count` tickets behind, `items` + `reserved` =
their sums, `best` = the most so far. -/
def drainLength (limit used : Nat) (tickets : List (Value × Nat))
    (count items reserved best : Nat := 0) : Nat :=
  match tickets with
  | [] => best
  | (command, reply) :: rest =>
    let items := items + schemaBound (settledSchema command)
    let reserved := reserved + reply
    let ceiling := max (refusalBound "drain") (drainBound + (items + count))
    if 16777216 < ceiling then best else
      drainLength limit used rest (count + 1) items reserved
        (if used + ceiling ≤ limit + reserved then count + 1 else best)

/-- The bytes that a reply without attachments takes (E-A14b H): its complete canonical header; one
that cannot be framed counts past the 16 MiB cap. -/
def headerBytes (value : Value) : Nat :=
  match DevProtocol.headed value with
  | .ok value => (Fvapi.Json.print value).size
  | .error _ => 16777217

def terminalCharge (state : Fvapi.Store.State) (id : String) (outcome : Value) : Nat :=
  max (headerBytes (DevRender.ok "completion" (.object [
    ("ticket", .str id), ("result", outcome)])))
    (headerBytes (DevRender.ok "drain" (.object [
      ("settled", .arr [.object [("ticket", .str id), ("result", outcome)]]),
      ("snapshot", DevRender.summary state)])))

end Fvapi.Store.DevReply
