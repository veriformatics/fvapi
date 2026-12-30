import Fvapi.Store.DevProtocol

namespace Fvapi.Store.DevProtocol

open Fvapi.Json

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

end Fvapi.Store.DevProtocol
