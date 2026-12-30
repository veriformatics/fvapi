import Fvapi.Http.Machine
import FvapiSpec.Http

/-! What is claimed of a connection's HTTP (domain Http; contract `docs/contracts/U7-server.md`
E). -/
namespace FvapiSelf.Http

open Fvapi.Http FvapiSpec.Http

/-- The reader finds a head, with what it says of its message, exactly where the grammar has one. A
text is one head at most, no head begins another one, + a head ends with its first empty line. -/
def Heads : Prop :=
  (∀ text head frame, readHead text = some (head, frame) ↔
    Spells text.data.toList head ∧ Frames head frame) ∧
  (∀ text rest a b, Spells text a → Spells (text ++ rest) b → a = b ∧ rest = []) ∧
  ∀ text head, Spells text head → (∃ front, text = front ++ crlf ++ crlf) ∧
    ∀ rest front back, text ++ rest = front ++ crlf ++ crlf ++ back → text.length ≤ front.length + 4

/-- Whatever came in, cut anyhow, + whatever was answered: what the machine said + what it wants are
the story's, which has one text + one want for each. -/
def Follows : Prop :=
  ∀ input answers told turn,
    Run ⟨Fvapi.Http.start, Turn.say, Turn.want, Turn.received, Turn.answered⟩
      input answers told turn →
    Story input answers told turn.want ∧
      ∀ told' want, Story input answers told' want → told' = told ∧ want = turn.want

/-- Who reads what is said by the grammar finds the reply that was given, no other: its status, its
body (none to a `HEAD`), what the body is, whether the connection ends, + every byte behind it. The
word for a peer that waits is a reply of its own. -/
def Replies : Prop :=
  (∀ method reply close, (replyText method reply close).data.toList = said method reply close) ∧
  (∀ method reply (close : Bool) rest, 200 ≤ reply.status → reply.status < 1000 →
    reply.status ≠ 204 → reply.status ≠ 304 →
    ∃ fields, (Names (valuesOf fields "connection") "close" ↔ close) ∧
      valuesOf fields "content-type" = [mediaType reply.kind] ∧
      ∀ status heard body behind,
        Hears (method = ascii "HEAD") (said method reply close ++ rest) status heard body behind ↔
          status = reply.status ∧ heard = fields ∧
            body = (if method = ascii "HEAD" then [] else reply.body.data.toList) ∧
            behind = rest) ∧
  ∀ toHead rest status fields body behind, Hears toHead (goOn ++ rest) status fields body behind ↔
    status = 100 ∧ fields = [] ∧ body = [] ∧ behind = rest

/-- What a connection keeps of the bytes that came, beside the head in hand: 81,920 at most, or less
than the body that the verdict on that head let in, while it waits for what is missing; beside a
body that is run, no more than that together. -/
def Holds : Prop :=
  ∀ input answers told turn,
    Run ⟨Fvapi.Http.start, Turn.say, Turn.want, Turn.received, Turn.answered⟩
      input answers told turn →
    (turn.held.size ≤ 81920 ∨ ∃ before said head length, answers = before ++ [.take] ∧
      Story input before said (.judge head length) ∧ turn.held.size < length ∧
      turn.want = .receive (.body (length - turn.held.size))) ∧
    ∀ head body, turn.want = .run head body → turn.held.size + body.size ≤ max 81920 body.size

end FvapiSelf.Http
