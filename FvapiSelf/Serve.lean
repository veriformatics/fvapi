import Fvapi.Serve.Core
import FvapiSpec.Check.Answer
import FvapiSpec.Serve
import FvapiSpec.Store.Formats

/-! What is claimed of a request's way through the service: who may ask, where it goes, what becomes
of it, what is told, all of it from the bytes of a connection on (domain Serve; contract
`docs/contracts/U7-server.md` E). -/
namespace FvapiSelf.Serve

open Fvapi.Http Fvapi.Json Fvapi.Serve FvapiSpec.Serve
open Fvapi.Wire hiding Bytes

/-- A key, + the file of the state, are read from their own texts, from no other. -/
def Keys : Prop :=
  (∀ text key, Key.read text = some key ↔ key.Fine ∧ text = key.text) ∧
  ∀ text founder, Founder.read text = some founder ↔ founder.Fine ∧ text = founder.text

/-- The one who asks is let in as the founder exactly where the file of the state grants it to the
key that he shows. -/
def Grants : Prop :=
  ∀ hash house file head founder,
    grant hash house file head = some founder ↔ Granted hash house file head founder

/-- The target is parted at its first `?`; the method + the path find the page's first row that
fits, with what stands where the row has no word. -/
def Routes : Prop :=
  (∀ target path query, Splits target path query ↔ pathOf target = path ∧ queryOf target = query) ∧
  ∀ head result, find head = result ↔ Finds head (pathOf head.target) result

/-- What the head alone is refused for. But for the service's own cap on a JSON body, the page's
relation refuses the whole request for the same, whatever body comes. -/
def Refuses : Prop :=
  (∀ route query length result,
    early route query length = result ↔ Early route query length result) ∧
  ∀ route query length failure body, early route query length = some failure → body.size = length →
    ((FvapiSpec.Wire.reviewedTable route).requestMode = .json → length ≤ 1048576) →
    FvapiSpec.Wire.RequestOutcome route query body (.error failure)

/-- A head's verdict, + the reply to a request that some head was let in with, are those of the
reviewed text, with every call that was made for them. -/
def Dispatches : Prop :=
  (∀ hash house script head length verdict calls,
    (judge hash house (scripted script) head length).run [] = (verdict, calls) ↔
      Judges hash house script head length verdict calls) ∧
  ∀ hash house before head length request taken script body told calls,
    Judges hash house before head length (.admitted request) taken →
    ((Fvapi.Serve.run hash (scripted script) request body).run [] = (told, calls) ↔
      Runs hash script request body told calls)

/-- From the bytes of a connection to the calls of the service. Whatever came, cut anyhow, +
whatever everything outside did: what was said + is wanted = the story of the answers that the
reviewed text has for the requests in those bytes, one for each time that the service was wanted;
what was called = the calls that it has for them, in their order. Of all that came 1 MiB at most is
held, a body that is run included. Each lookup is one that the claims of domain Lookup speak of,
each check one for those of domain Check. -/
def Carries : Prop :=
  ∀ hash house input moments asked told calls turn hand,
    Lives ⟨(Fvapi.Http.start, none), fun state => state.1.say, fun state => state.1.want,
      fun state piece => (state.1.received piece, state.2),
      fun world stopping state => (plain hash house world (pure stopping)).answer state.1 state.2⟩
      input moments asked told calls (turn, hand) →
    (∃ answers waiting, answers.length = asked ∧
      Serves hash house input moments answers calls waiting ∧
      FvapiSpec.Http.Story input answers told turn.want) ∧
    (turn.held.size ≤ 1048576 ∧
      ∀ head body, turn.want = .run head body → turn.held.size + body.size ≤ 1048576) ∧
    (FvapiSpec.Store.Formats.HashShape hash →
      (∀ moment ∈ moments, moment.clock ≤ 9007199254740991) →
      (∀ ask, .perform (.lookup ask) ∈ calls → FvapiSpec.Lookup.Proper ask) ∧
      ∀ ask, .perform (.check ask) ∈ calls → FvapiSpec.Check.Proper hash ask)

/-- What is sent is what was made where a client of the page reads it, else the service's own
failure: each is read, with one of the page's statuses; bytes that a name stands for are read as
they are, or as that failure. No refusal turns into it, but the two that say more than an error
does; one without a key reads his own refusal on every route that wants one. -/
def Conforms : Prop :=
  (∀ route made told, send route made = told ↔ Sends route made told) ∧
  (∀ route made, ∃ read, FvapiSpec.Wire.ResponseOutcome route (send route made).reply.status
    (send route made).reply.body (.ok (.json read)) ∧
    (send route made).reply.status ∈ [200, 202, 400, 401, 404, 409, 413, 422, 500, 503]) ∧
  (∀ hash request bytes told, hand hash request bytes = told ↔ Hands hash request bytes told) ∧
  (∀ hash request bytes, let told := hand hash request bytes
    FvapiSpec.Wire.ResponseOutcome request.route told.reply.status told.reply.body
      (.ok (.bytes bytes)) ∧ told.reply.kind = .octets ∨
    ∃ read, FvapiSpec.Wire.ResponseOutcome request.route told.reply.status told.reply.body
      (.ok (.json read)) ∧ told.reply.kind = .json ∧ told.sound = false) ∧
  (∀ route failure (detail : String), detail.utf8ByteSize ≤ 4096 → failure ≠ .lookupMiss →
    failure ≠ .notAdmitted → (send route (refusal route failure detail)).sound = true) ∧
  ∀ route, route ≠ .health → ∃ read,
    FvapiSpec.Wire.ResponseOutcome route nobody.status nobody.body (.ok (.json read))

end FvapiSelf.Serve
