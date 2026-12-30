/-! What one connection of the service is about: the words that the machine + the reviewed text of
`FvapiSpec.Http` share (contract `docs/contracts/U7-server.md` part B; RFC 9112, RFC 9110). -/
namespace Fvapi.Http

/-! ## Bytes -/

abbrev Bytes := List UInt8

/-- The bytes of a text of ASCII characters. -/
def ascii (text : String) : Bytes := text.toList.map fun c => c.toNat.toUInt8

def crlf : Bytes := [13, 10]

def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

def letter (b : UInt8) : Bool := (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90)

/-- RFC 9110 § 5.6.2. -/
def tokenByte (b : UInt8) : Bool :=
  letter b || digit b || (ascii "!#$%&'*+-.^_`|~").contains b

/-- Visible, no `#`. -/
def targetByte (b : UInt8) : Bool := 33 ≤ b && b ≤ 126 && b != 35

/-- A space, a tab. -/
def blank (b : UInt8) : Bool := b = 32 || b = 9

/-- RFC 9110 § 5.5. -/
def valueByte (b : UInt8) : Bool := b = 9 || (32 ≤ b && b ≤ 126) || 128 ≤ b

def hostByte (b : UInt8) : Bool := letter b || digit b || (ascii "-._:[]").contains b

/-- A–Z as a–z. -/
def lower (text : Bytes) : Bytes := text.map fun b => if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- The number that these digits write. -/
def number (digits : Bytes) : Nat := digits.foldl (fun n b => 10 * n + (b.toNat - 48)) 0

/-! ## A message -/

/-- One field line, the blanks around its value left out. -/
structure Field where
  name : Bytes
  value : Bytes
  deriving DecidableEq, Repr

structure Head where
  method : Bytes
  target : Bytes
  fields : List Field
  deriving DecidableEq, Repr

/-- The values of all fields of this name, a lowercase one, in their order. -/
def valuesOf (fields : List Field) (name : String) : List Bytes :=
  (fields.filter fun field => lower field.name = ascii name).map Field.value

def Head.values (head : Head) (name : String) : List Bytes := valuesOf head.fields name

/-- The most bytes that a head has, its empty line included. -/
def headLimit : Nat := 16384

/-- What a head says of its message + of the connection behind it. -/
structure Frame where
  /-- Of the body, in bytes. -/
  length : Nat
  /-- The reply is the connection's last. -/
  close : Bool
  /-- The peer waits for a word before it sends the body. -/
  expects : Bool
  deriving DecidableEq, Repr

/-! ## What is said -/

/-- What a body is: the text of a JSON value | bytes under their name. -/
inductive Kind
  | json
  | octets
  deriving DecidableEq, Repr

/-- Its media type. -/
def Kind.text : Kind → String
  | .json => "application/json"
  | .octets => "application/octet-stream"

/-- `last`: the service takes no other request on this connection. -/
structure Reply where
  status : Nat
  body : ByteArray
  last : Bool := false
  kind : Kind := .json
  deriving DecidableEq

/-- RFC 9110 § 15. -/
def reason : Nat → String
  | 200 => "OK" | 202 => "Accepted" | 400 => "Bad Request" | 401 => "Unauthorized"
  | 404 => "Not Found" | 409 => "Conflict" | 413 => "Content Too Large"
  | 422 => "Unprocessable Content" | 503 => "Service Unavailable" | _ => "Internal Server Error"

def headLine (text : String) : Bytes := ascii text ++ crlf

/-- A reply's text up to its body: `HEAD` gets no more. -/
def lead (toHead : Bool) (kind : Kind) (status length : Nat) (close : Bool) : Bytes :=
  headLine ("HTTP/1.1 " ++ toString status ++ " " ++ reason status) ++
  headLine ("content-type: " ++ kind.text) ++
  (if toHead then [] else headLine ("content-length: " ++ toString length)) ++
  headLine "cache-control: no-store" ++
  (if status = 401 then headLine "www-authenticate: Bearer realm=\"fvapi\"" else []) ++
  (if status = 503 then headLine "retry-after: 1" else []) ++
  (if close then headLine "connection: close" else []) ++ crlf

/-- For a peer that waits before it sends its body. -/
def goOn : Bytes := headLine "HTTP/1.1 100 Continue" ++ crlf

/-- To what is no message. -/
def malformed : Reply where
  status := 400
  body := "{\"detail\":\"these bytes are no request of HTTP/1.1 as this service reads it\",\
    \"error\":\"malformed\"}".toUTF8
  last := true

/-- To a head without an end. -/
def tooLarge : Reply where
  status := 413
  body := "{\"detail\":\"the head has more than 16384 bytes\",\"error\":\"too_large\"}".toUTF8
  last := true

/-! ## What passes between the machine + the service -/

/-- What the service answers. A head that it was asked to judge: its body may come | a refusal. A
request that it was asked to run: the reply. -/
inductive Answer
  | take
  | reply (reply : Reply)
  deriving DecidableEq

/-- What of a request is waited for: its first byte | the rest of its head | so many bytes of its
body. -/
inductive Phase
  | idle
  | head
  | body (missing : Nat)
  deriving DecidableEq, Repr

/-- The most bytes that one receive may bring. -/
def Phase.most : Phase → Nat
  | .body missing => min missing 65536
  | _ => 65536

/-- What a connection needs next, once all that was to be said is out. -/
inductive Want
  | receive (phase : Phase)
  /-- May the body come that this head speaks of? -/
  | judge (head : Head) (length : Nat)
  | run (head : Head) (body : ByteArray)
  | close
  deriving DecidableEq

end Fvapi.Http
