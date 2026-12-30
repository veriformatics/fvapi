import Fvapi.Http.Machine

/-! Fuzz target `http-machine` (contract `docs/contracts/U7-server.md` F): the compiled machine of a
connection on any stream. Its first six bytes say how the rest is cut; cut or whole, the same is
said, the same requests are run; each head that is taken is read back from its own text; a
connection holds no more than the claim `Holds` has. A violation panics, an abort under
`LEAN_ABORT_ON_PANIC=1` = the engine's crash. -/
namespace FvapiFuzz

open Fvapi.Http

private structure Seen where
  said : ByteArray := .empty
  runs : List (Head × ByteArray) := []
  over : Bool := false
  fine : Bool := true

/-- The head as its grammar spells it. -/
private def spelled (head : Head) : ByteArray :=
  let field (field : Field) : Bytes := field.name ++ ascii ": " ++ field.value ++ crlf
  (head.method ++ ascii " " ++ head.target ++ ascii " HTTP/1.1" ++ crlf ++
    head.fields.flatMap field ++ crlf).toByteArray

/-- A service that lets in what is at most 1 MiB + tells each request its body's length. -/
private partial def feed (turn : Turn) (pieces : List ByteArray) (seen : Seen) : Seen :=
  let held := match turn.stage with
    | .body _ frame => max 81920 frame.length
    | _ => 81920
  let fine := seen.fine && turn.held.size ≤ held
  let seen := { seen with said := seen.said ++ turn.say, fine }
  match turn.want with
  | .close => { seen with over := true }
  | .judge head length =>
    let back := (readHead (spelled head)).map fun (head, frame) => (head, frame.length)
    let seen := { seen with fine := seen.fine && back == some (head, length) }
    if length ≤ 1048576 then feed (turn.answered .take) pieces seen
    else feed (turn.answered (.reply { status := 413, body := "{}".toUTF8 })) pieces seen
  | .run head body =>
    let reply : Reply := { status := 200, body := (toString body.size).toUTF8 }
    feed (turn.answered (.reply reply)) pieces { seen with runs := (head, body) :: seen.runs }
  | .receive phase => match pieces with
    | [] => seen
    | piece :: rest =>
      if piece.isEmpty then feed { turn with say := .empty } rest seen else
      let most := phase.most
      let rest := if piece.size ≤ most then rest else piece.extract most piece.size :: rest
      feed (turn.received (piece.extract 0 most)) rest seen

/-- Pieces of 1 to `most` bytes, by a fixed generator. -/
private partial def cut (stream : ByteArray) (seed most : Nat) (start : Nat := 0) :
    List ByteArray :=
  if stream.size ≤ start then [] else
    let seed := (seed * 1103515245 + 12345) % 2147483648
    let stop := start + 1 + (seed / 65536) % most
    stream.extract start stop :: cut stream seed most stop

@[export fvapi_fuzz_http_machine]
def httpMachineTarget (input : ByteArray) : UInt8 :=
  let byte (i : Nat) : Nat := (input[i]?.getD 0).toNat
  let seed := byte 0 + 256 * byte 1 + 65536 * byte 2 + 16777216 * byte 3
  -- Many small pieces of a long stream would only cost time.
  let stream := input.extract 6 input.size
  let most := max (1 + byte 4 + 256 * byte 5) (stream.size / 512)
  let whole := feed start [stream] {}
  let pieces := feed start (cut stream seed most) {}
  if !(whole.fine && pieces.fine) then
    panic! "http-machine: a head that is not read back, or more held than claimed"
  else if whole.said != pieces.said || whole.runs != pieces.runs || whole.over != pieces.over then
    panic! "http-machine: another story where the stream is cut"
  else 0

end FvapiFuzz
