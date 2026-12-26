import Fvapi.Store.Codec
import Fvapi.Json.Size
import Fvapi.Json.Stream

namespace Fvapi.Store.DevProtocol

open Fvapi.Json

structure Attachment where
  id : String
  data : ByteArray

structure Frame where
  header : Value
  attachments : List Attachment

private def attachmentSchema : Schema := .record [required "id" (atom .id128),
  required "bytes" (atom .number), required "sha256" (atom .sha256)]

def decimal (text : String) : Option Nat := do
  let value ← text.toNat?
  if toString value = text then some value else none

private def readLine (input : IO.FS.Stream) : IO (Except String (Option ByteArray)) := do
  let mut bytes := ByteArray.empty
  while bytes.size ≤ 128 do
    let next ← input.read 1
    if next.isEmpty then
      return if bytes.isEmpty then .ok none else .error "short_length_line"
    let byte := next[0]!
    if byte = 10 then return .ok (some bytes)
    bytes := bytes.push byte
  return .error "length_line"

private def readExactly (input : IO.FS.Stream) (count : Nat) : IO (Except String ByteArray) := do
  let mut bytes := ByteArray.empty
  while bytes.size < count do
    let next ← input.read (min (count - bytes.size) 65536).toUSize
    if next.isEmpty then return .error "short_body"
    bytes := bytes ++ next
  -- A staged blob keeps this buffer; appending leaves up to twice its bytes.
  return .ok (bytes.extract 0 bytes.size)

private def lineText (bytes : ByteArray) : Except String String :=
  match String.fromUTF8? bytes with
  | none => .error "length_line"
  | some text => .ok text

private def lengthLine (bytes : ByteArray) : Except String Nat := do
  let text ← lineText bytes
  let some value := decimal text | throw "length_line"
  return value

private def requiredLine (input : IO.FS.Stream) : IO (Except String ByteArray) := do
  match ← readLine input with
  | .error error => return .error error
  | .ok none => return .error "short_length_line"
  | .ok (some bytes) => return .ok bytes

private def metadata (header : Value) : Except String (List Value) := do
  let some (.arr values) := member header "blobs" | throw "attachment_metadata"
  if Denotes (.array 0 1024 attachmentSchema) (.arr values) ∧
      ((values.map fun value => textAt value "id")).Nodup then return values
  else throw "attachment_metadata"

private def readAttachments (input : IO.FS.Stream) (metas : List Value) :
    IO (Except String (List Attachment)) := do
  let mut attachments := []
  for info in metas do
    let line ← requiredLine input
    let .ok line := line | return .error "attachment_line"
    let .ok line := lineText line | return .error "attachment_line"
    let [id, sizeText] := line.splitOn " " | return .error "attachment_line"
    let some size := decimal sizeText | return .error "attachment_line"
    if id ≠ textAt info "id" ∨ size ≠ numberAt info "bytes" then
      return .error "attachment_binding"
    let .ok data ← readExactly input size | return .error "short_attachment"
    if sha256 data ≠ ⟨textAt info "sha256"⟩ then
      return .error "attachment_digest"
    attachments := ⟨id, data⟩ :: attachments
  return .ok attachments.reverse

/-- EOF is valid only between complete frames; binary attachments never enter JSON strings. -/
def readFrame (input : IO.FS.Stream) : IO (Except String (Option Frame)) := do
  let line ← readLine input
  let .ok line := line | return .error "header_length"
  let some line := line | return .ok none
  let .ok headerSize := lengthLine line | return .error "header_length"
  if 16777216 < headerSize then return .error "header_length"
  let .ok bytes ← readExactly input headerSize | return .error "short_header"
  let .ok header := Fvapi.Json.decode bytes | return .error "header_json"
  let .obj _ := header | return .error "header_object"
  if bytes ≠ Fvapi.Json.print header then return .error "header_canonical"
  let .ok metas := metadata header | return .error "attachment_metadata"
  let .ok countBytes ← requiredLine input | return .error "attachment_count"
  let .ok count := lengthLine countBytes | return .error "attachment_count"
  if count ≠ metas.length then return .error "attachment_count"
  let .ok attachments ← readAttachments input metas | return .error "attachments"
  return .ok (some ⟨header, attachments⟩)

private def attachmentMeta (attachment : Attachment) : Value := .object [
  ("id", .str attachment.id), ("bytes", .int attachment.data.size),
  ("sha256", .str (Fvapi.Hash.hex (Fvapi.Hash.sha256 attachment.data)))]

def completeHeader (header : Value) (attachments : List Attachment := []) : Except String Value :=
  match header with
  | .obj fields => .ok (Value.object ((fields.filter fun field => field.1 != "blobs") ++
      [("blobs", .arr (attachments.map attachmentMeta))]))
  | _ => .error "response_header"

def writeFrame (output : IO.FS.Stream) (header : Value)
    (attachments : List Attachment := []) : IO Unit := do
  let .ok header := completeHeader header attachments |
    throw (IO.userError "store: response_header")
  let bytes := Fvapi.Json.print header
  if 16777216 < bytes.size then throw (IO.userError "store: response_header_limit")
  output.putStr s!"{bytes.size}\n"
  output.write bytes
  output.putStr s!"{attachments.length}\n"
  for attachment in attachments do
    output.putStr s!"{attachment.id} {attachment.data.size}\n"
    output.write attachment.data
  output.flush

/-- SW-N26s block bound (bytes): the stream owner's buffer, sized under the tightest co-held
diagnostic budget (A64 / contract v2.2: 592 B at R1-b for every co-held state). -/
def blockBytes : Nat := 256

/-- SW-N26s: the V01 frame with its header printed by the resumable printer
(`Fvapi.Json.Stream`) in blocks of at most `blockBytes` when every step is (the block is written
before an append that would pass it: contract v2.4 Writer), never as a whole print; the
length line from the count (`printSize` = the print's size). Bytes = `writeFrame`'s
(`FvapiProof.Store.N26Writer`). -/
def writeFrameStreamed (output : IO.FS.Stream) (header : Value)
    (attachments : List Attachment := []) : IO Unit := do
  let .ok header := completeHeader header attachments |
    throw (IO.userError "store: response_header")
  let size := Fvapi.Json.printSize header
  if 16777216 < size then throw (IO.userError "store: response_header_limit")
  output.putStr s!"{size}\n"
  let mut frames := [Fvapi.Json.Stream.Frame.val header]
  let mut block := ByteArray.emptyWithCapacity blockBytes
  repeat
    match Fvapi.Json.Stream.step frames with
    | none => break
    | some (bytes, rest) =>
      if 0 < block.size ∧ blockBytes < block.size + bytes.size then
        output.write block
        block := ByteArray.emptyWithCapacity blockBytes
      block := block ++ bytes
      frames := rest
      if blockBytes ≤ block.size then
        output.write block
        block := ByteArray.emptyWithCapacity blockBytes
  output.write block
  output.putStr s!"{attachments.length}\n"
  for attachment in attachments do
    output.putStr s!"{attachment.id} {attachment.data.size}\n"
    output.write attachment.data
  output.flush

end Fvapi.Store.DevProtocol
