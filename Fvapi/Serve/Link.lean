import Fvapi.Serve.Core
import Fvapi.Sys.Net
import Std.Sync.Mutex

/-! Carries out what the machine of a connection wants (contract `docs/contracts/U7-server.md` B4,
B7–B10, D3). It decides nothing about a request. -/
namespace Fvapi.Serve

open Fvapi.Http Fvapi.Sys

/-- Times in ms. -/
structure Limits where
  /-- Longer than the proxy keeps an idle connection: it never sends into one that ends here. -/
  idle : Nat := 150000
  head : Nat := 10000
  body : Nat := 60000
  /-- So long nothing of a reply goes out: it is given up. -/
  stall : Nat := 60000
  reply : Nat := 300000
  linger : Nat := 1000

/-- A service that is told what became of its requests. -/
structure Host (Held : Type) extends Service IO Held where
  /-- What came is no message: the machine's own refusal, as a request that was judged. -/
  strange : Reply → IO Held
  /-- The request is over. Once for each that was judged. `sent`: all of the text that went out with
  the reply is out. -/
  settle : Held → (sent : Bool) → IO Unit

private def Limits.of (limits : Limits) : Phase → Nat
  | .idle => limits.idle
  | .head => limits.head
  | .body _ => limits.body

/-- What a wait is for, whatever is missing: the time of one kind of wait runs on. -/
private def kind : Phase → Nat
  | .idle => 0
  | .head => 1
  | .body _ => 2

/-- The machine's own refusals, as they are said. -/
private def refusals : List (Reply × ByteArray) :=
  [malformed, tooLarge].map fun reply => (reply, replyText [] reply true)

/-- The one that a text ends with. -/
private def refusedWith (say : ByteArray) : Option Reply :=
  (refusals.find? fun (_, text) => say.extract (say.size - text.size) say.size = text).map (·.1)

/-- One connection from its first byte to its end; the caller closes it. -/
def converse {Held : Type} (host : Host Held) (limits : Limits) (system : Net.System) :
    IO Unit := do
  -- A reference: the last clause reads what stands there when the body throws.
  let hand ← IO.mkRef (none : Option (Hand Held))
  let settle (sent : Bool) : IO Unit := do
    if let some hand ← hand.swap none then host.settle hand.held sent
  let mut turn := Http.start
  let mut clock : Option (Nat × Nat) := none
  try
    repeat
      unless turn.say.isEmpty do
        let refusal := if turn.want matches .close then refusedWith turn.say else none
        let strange ← refusal.mapM host.strange
        let deadline := (← system.now) + limits.reply
        let sent := (← Net.send system turn.say limits.stall deadline) matches .all
        if (← hand.get).any (·.done) then settle sent
        strange.forM (host.settle · sent)
        unless sent do break
      match turn.want with
      | .receive phase =>
        let deadline ← match clock with
          | some (waited, deadline) =>
            if waited = kind phase then pure deadline
            else pure ((← system.now) + limits.of phase)
          | none => pure ((← system.now) + limits.of phase)
        clock := some (kind phase, deadline)
        let .bytes piece ← Net.receive system phase.most deadline (kind phase = 0) | break
        turn := turn.received piece
      | .close =>
        system.shut
        Net.drain system 1048576 ((← system.now) + limits.linger)
        break
      | _ =>
        let (next, made) ← host.answer turn (← hand.get)
        hand.set made
        turn := next
        -- A body's time runs from its verdict, the word for a peer that waits included.
        let now ← system.now
        clock := if made.any (!·.done) then some (kind (.body 0), now + limits.body) else none
  finally settle false

/-- Where the threads that serve take their connections from. -/
structure Door where
  listener : Net.Listener
  stop : Net.Stop
  /-- One at a time asks. -/
  turn : Std.Mutex Unit
  /-- Since when (ms) none came for want of what the system gives. -/
  trouble : IO.Ref (Option Nat)
  /-- Told where that begins. -/
  report : (error : Nat) → IO Unit

/-- One of the threads that serve, each one connection at a time ⇒ their number bounds the
connections; the next one waits in the kernel. -/
partial def worker {Held : Type} (door : Door) (limits : Limits) (host : Host Held) :
    IO Unit := do
  let next ← door.turn.atomically do
    let next ← door.listener.accept door.stop
    if next matches .failed _ then discard (door.stop.wait 100)
    return next
  match next with
  | .stopped => return
  | .failed error =>
    let now ← IO.monoMsNow
    if ← door.trouble.modifyGet fun since => (since.isNone, some (since.getD now)) then
      door.report error
  | .peer peer =>
    door.trouble.set none
    try converse host limits (peer.system door.stop)
    catch _ => pure ()
    finally peer.close
  worker door limits host

end Fvapi.Serve
