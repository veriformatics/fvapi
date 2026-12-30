import Fvapi.Store.ObserveReply
import FvapiRef.Store.ObserveBuild

/-! What an observation reply stands for: the header + the attachments that the frozen driver built.
The driver writes the same frame from the machine; `FvapiProof.Store.N26Inline` ties the two. -/
namespace Fvapi.Store.ObserveReply

open Fvapi.Json ModelIO

/-- The stopped reply's header around its observation. -/
def Stop.header (stop : Stop) (acknowledged : Hist Acknowledgment) (observation : Value) : Value :=
  Value.object [("op", .str stop.op), ("decision", .str "pending"),
    ("stopped", stoppedValue stop.id stop.point (pendingObject stop.core stop.accepted)),
    ("observation", observation),
    ("acknowledged", .arr (acknowledged.map fun ack => .str ack.ticket))]

/-- The frozen reply it stands for: header + attachments. -/
def Inline.denote (r : Inline) : Value × List DevProtocol.Attachment :=
  match ObserveBuild.build r.machine with
  | .error _ => (.null, [])
  | .ok (observation, attachments) =>
    (match r.stop with
    | none => DevRender.ok "observe" observation
    | some stop => stop.header r.machine.acknowledged observation, attachments)

def Reply.denote : Reply → Value × List DevProtocol.Attachment
  | .value header attachments => (header, attachments)
  | .inline reply => reply.denote

end Fvapi.Store.ObserveReply
