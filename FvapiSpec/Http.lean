import Fvapi.Http.Types

/-! HTTP/1.1 as the service speaks it behind its one proxy (contract
`docs/contracts/U7-server.md` part B; RFC 9112, RFC 9110): which bytes are a head, what a head says
of its message, the story of one connection. -/
namespace FvapiSpec.Http

open Fvapi.Http

/-! ## A head (RFC 9112 § 3, § 5) -/

def Token (text : Bytes) : Prop := text ≠ [] ∧ text.all tokenByte

def Target (text : Bytes) : Prop := text.head? = some 47 ∧ text.all targetByte

/-- No blank at either end. -/
def Value (text : Bytes) : Prop :=
  text.all valueByte ∧ ¬text.head?.any blank ∧ ¬text.getLast?.any blank

/-- One field line with its end. -/
inductive Line : Bytes → Field → Prop
  | line (field : Field) (before after : Bytes) : Token field.name → Value field.value →
      before.all blank → after.all blank →
      Line (field.name ++ ascii ":" ++ before ++ field.value ++ after ++ crlf) field

inductive Lines : Bytes → List Field → Prop
  | none : Lines [] []
  | more {first rest : Bytes} {field : Field} {fields : List Field} :
      Line first field → Lines rest fields → Lines (first ++ rest) (field :: fields)

/-- The text spells the head: the request line, the field lines, the empty line. -/
inductive Spells : Bytes → Head → Prop
  | spells (head : Head) (lines : Bytes) : Token head.method → Target head.target →
      Lines lines head.fields →
      Spells (head.method ++ ascii " " ++ head.target ++ ascii " HTTP/1.1" ++ crlf ++ lines ++
        crlf) head

/-! ## What a head says of its message (RFC 9112 § 3.2, § 6, § 9.6; RFC 9110 § 10.1.1) -/

/-- One of these values has this word between its commas, whatever its case, blanks around it. -/
def Names (values : List Bytes) (word : String) : Prop :=
  ∃ text ∈ values, ∃ member ∈ text.splitOn 44, ∃ before own after : Bytes,
    member = before ++ own ++ after ∧ before.all blank ∧ after.all blank ∧ lower own = ascii word

/-- One host, a length at most, no other way to end a body. -/
structure Frames (head : Head) (frame : Frame) : Prop where
  host : ∃ text, head.values "host" = [text] ∧ text ≠ [] ∧ text.length ≤ 255 ∧ text.all hostByte
  coding : head.values "transfer-encoding" = []
  length : (head.values "content-length" = [] ∧ frame.length = 0) ∨
    ∃ digits, head.values "content-length" = [digits] ∧ digits ≠ [] ∧ digits.all digit ∧
      frame.length = number digits
  close : frame.close ↔ Names (head.values "connection") "close"
  expects : frame.expects ↔ Names (head.values "expect") "100-continue"

/-- A message begins the input: its head, what that says, all that has come behind the head. -/
def Begins (input : Bytes) (head : Head) (frame : Frame) (rest : Bytes) : Prop :=
  ∃ text, input = text ++ rest ∧ text.length ≤ headLimit ∧ Spells text head ∧ Frames head frame

/-- An empty line ends within the length of a head. -/
def Ended (input : Bytes) : Prop :=
  ∃ front back, input = front ++ crlf ++ crlf ++ back ∧ front.length + 4 ≤ headLimit

/-! ## What a peer reads (RFC 9112 § 4, § 6.3) -/

/-- Such a reply ends with its empty line, whatever its fields say. -/
def Bare (toHead : Prop) (status : Nat) : Prop :=
  toHead ∨ (100 ≤ status ∧ status < 200) ∨ status = 204 ∨ status = 304

/-- These bytes begin with a reply of this status, these fields, this body: the reading of one who
knows the grammar + whether he asked by `HEAD`. The last bytes come behind the reply. -/
inductive Hears (toHead : Prop) : Bytes → Nat → List Field → Bytes → Bytes → Prop
  | hears (digits phrase lines : Bytes) (fields : List Field) (body rest : Bytes) :
      digits.length = 3 → digits.all digit → phrase.all valueByte → Lines lines fields →
      (Bare toHead (number digits) → body = []) →
      (¬Bare toHead (number digits) → valuesOf fields "transfer-encoding" = [] ∧
        ∃ length, valuesOf fields "content-length" = [length] ∧ length ≠ [] ∧ length.all digit ∧
          number length = body.length) →
      Hears toHead (ascii "HTTP/1.1 " ++ digits ++ ascii " " ++ phrase ++ crlf ++ lines ++ crlf ++
        body ++ rest) (number digits) fields body rest

/-! ## The story of a connection -/

/-- What a body is, as the field `content-type` says it. -/
def mediaType : Kind → Bytes
  | .json => ascii "application/json"
  | .octets => ascii "application/octet-stream"

/-- The text of a reply to a request of this method. -/
def said (method : Bytes) (reply : Reply) (close : Bool) : Bytes :=
  if method = ascii "HEAD" then lead true reply.kind reply.status 0 close
  else lead false reply.kind reply.status reply.body.size close ++ reply.body.data.toList

/-- Behind the verdict that lets a body in. -/
def letsIn (frame : Frame) : Bytes := if frame.expects ∧ frame.length ≠ 0 then goOn else []

/-- For all the bytes that came in + all the answers of the service: all that is to be said + what
is wanted next. Written request by request, as if everything had been there at once. -/
inductive Story : Bytes → List Answer → Bytes → Want → Prop
  | waits {input : Bytes} : ¬Ended input → input.length < headLimit →
      Story input [] [] (.receive (if input = [] then .idle else .head))
  | large {input : Bytes} : ¬Ended input → headLimit ≤ input.length →
      Story input [] (said [] tooLarge true) .close
  | broken {input : Bytes} : Ended input → (¬∃ head frame rest, Begins input head frame rest) →
      Story input [] (said [] malformed true) .close
  | asks {input rest : Bytes} {head : Head} {frame : Frame} : Begins input head frame rest →
      Story input [] [] (.judge head frame.length)
  /-- A refusal uses up no byte of a body: with one spoken of the connection ends. -/
  | refused {input rest : Bytes} {head : Head} {frame : Frame} {reply : Reply} :
      Begins input head frame rest → (reply.last ∨ frame.close ∨ frame.length ≠ 0) →
      Story input [.reply reply] (said head.method reply true) .close
  | passes {input rest : Bytes} {head : Head} {frame : Frame} {reply : Reply}
      {answers : List Answer} {more : Bytes} {want : Want} :
      Begins input head frame rest → ¬(reply.last ∨ frame.close ∨ frame.length ≠ 0) →
      Story rest answers more want →
      Story input (.reply reply :: answers) (said head.method reply false ++ more) want
  | lets {input rest : Bytes} {head : Head} {frame : Frame} : Begins input head frame rest →
      rest.length < frame.length →
      Story input [.take] (letsIn frame) (.receive (.body (frame.length - rest.length)))
  | runs {input rest : Bytes} {head : Head} {frame : Frame} {body : ByteArray} :
      Begins input head frame rest → frame.length ≤ rest.length →
      body.data.toList = rest.take frame.length →
      Story input [.take] (letsIn frame) (.run head body)
  | ends {input rest : Bytes} {head : Head} {frame : Frame} {reply : Reply} :
      Begins input head frame rest → frame.length ≤ rest.length → (reply.last ∨ frame.close) →
      Story input [.take, .reply reply] (letsIn frame ++ said head.method reply true) .close
  | goesOn {input rest : Bytes} {head : Head} {frame : Frame} {reply : Reply}
      {answers : List Answer} {more : Bytes} {want : Want} :
      Begins input head frame rest → frame.length ≤ rest.length → ¬(reply.last ∨ frame.close) →
      Story (rest.drop frame.length) answers more want →
      Story input (.take :: .reply reply :: answers)
        (letsIn frame ++ said head.method reply false ++ more) want

/-! ## A machine -/

/-- What keeps one connection: how it begins, what a state says + wants, what follows on bytes, on
an answer. -/
structure Machine (State : Type) where
  start : State
  say : State → ByteArray
  want : State → Want
  received : State → ByteArray → State
  answered : State → Answer → State

/-- A head is let in or refused; a request gets its reply. -/
def Fits : Want → Answer → Prop
  | .judge _ _, _ => True
  | .run _ _, .reply _ => True
  | _, _ => False

/-- What can have come about: bytes as they were asked for, cut anyhow, any answers in their
place. -/
inductive Run {State : Type} (machine : Machine State) :
    Bytes → List Answer → Bytes → State → Prop
  | start : Run machine [] [] (machine.say machine.start).data.toList machine.start
  | received {input : Bytes} {answers : List Answer} {all : Bytes} {state : State} {phase : Phase}
      {piece : ByteArray} : Run machine input answers all state →
      machine.want state = .receive phase → 0 < piece.size → piece.size ≤ phase.most →
      Run machine (input ++ piece.data.toList) answers
        (all ++ (machine.say (machine.received state piece)).data.toList)
        (machine.received state piece)
  | answered {input : Bytes} {answers : List Answer} {all : Bytes} {state : State}
      {answer : Answer} : Run machine input answers all state →
      Fits (machine.want state) answer →
      Run machine input (answers ++ [answer])
        (all ++ (machine.say (machine.answered state answer)).data.toList)
        (machine.answered state answer)

end FvapiSpec.Http
