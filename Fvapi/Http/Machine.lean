import Fvapi.Http.Head

/-! The machine of one connection (contract `docs/contracts/U7-server.md` B7, B8). Pure: what it
wants is carried out by `Fvapi.Serve.Link`. -/
namespace Fvapi.Http

/-- Where a connection stands. -/
inductive Stage
  /-- No empty line ends within so many first bytes of what is held. -/
  | head (scanned : Nat)
  /-- The service was asked about this head; what came behind it is held. -/
  | judged (head : Head) (frame : Frame)
  | body (head : Head) (frame : Frame)
  /-- The service was asked to run this request; what came behind it is held. -/
  | running (head : Head) (frame : Frame)
  | over
  deriving DecidableEq

/-- What a step came to: `say` goes out whole, then `want` is carried out. -/
structure Turn where
  held : ByteArray
  stage : Stage
  say : ByteArray
  want : Want
  deriving DecidableEq

def replyText (method : Bytes) (reply : Reply) (close : Bool) : ByteArray :=
  if method = ascii "HEAD" then (lead true reply.kind reply.status 0 close).toByteArray
  else (lead false reply.kind reply.status reply.body.size close).toByteArray ++ reply.body

def ending (say : ByteArray) : Turn := ⟨ByteArray.empty, .over, say, .close⟩

/-- At the start of a request: `held` = what is there of it. -/
def look (say held : ByteArray) (scanned : Nat) : Turn :=
  match emptyLine held (scanned - 3) (min held.size headLimit) with
  | some size =>
    match readHead (held.extract 0 size) with
    | some (head, frame) =>
      ⟨held.extract size held.size, .judged head frame, say, .judge head frame.length⟩
    | none => ending (say ++ replyText [] malformed true)
  | none =>
    if headLimit ≤ held.size then ending (say ++ replyText [] tooLarge true)
    else ⟨held, .head held.size, say, .receive (if held.isEmpty then .idle else .head)⟩

/-- Behind the verdict that lets a body in. A body that ends what is held is handed on as it is:
one of 1 MiB is not copied. -/
def gather (say held : ByteArray) (head : Head) (frame : Frame) : Turn :=
  if held.size = frame.length then
    ⟨ByteArray.empty, .running head frame, say, .run head held⟩
  else if frame.length < held.size then
    ⟨held.extract frame.length held.size, .running head frame, say,
      .run head (held.extract 0 frame.length)⟩
  else ⟨held, .body head frame, say, .receive (.body (frame.length - held.size))⟩

def start : Turn := look ByteArray.empty ByteArray.empty 0

/-- These bytes have come. -/
def Turn.received (turn : Turn) (piece : ByteArray) : Turn :=
  let ⟨held, stage, _, want⟩ := turn
  match stage with
  | .head scanned => look ByteArray.empty (held ++ piece) scanned
  | .body head frame => gather ByteArray.empty (held ++ piece) head frame
  | stage => ⟨held, stage, ByteArray.empty, want⟩

/-- This is the service's answer. The room for a body is made at once, as long as its length is one
that is let in anywhere: it grows in place. -/
def Turn.answered (turn : Turn) (answer : Answer) : Turn :=
  let ⟨held, stage, _, want⟩ := turn
  match stage, answer with
  | .judged head frame, .take =>
    gather (if frame.expects ∧ frame.length ≠ 0 then goOn.toByteArray else ByteArray.empty)
      (ByteArray.emptyWithCapacity (min frame.length 1048576) ++ held) head frame
  | .judged head frame, .reply reply =>
    if reply.last ∨ frame.close ∨ frame.length ≠ 0 then ending (replyText head.method reply true)
    else look (replyText head.method reply false) held 0
  | .running head frame, .reply reply =>
    if reply.last ∨ frame.close then ending (replyText head.method reply true)
    else look (replyText head.method reply false) held 0
  | stage, _ => ⟨held, stage, ByteArray.empty, want⟩

end Fvapi.Http
