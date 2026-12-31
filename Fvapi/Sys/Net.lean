/-! The service's sockets (contract `docs/contracts/U7-server.md` part D): TCP on loopback. C issues
one system call a function (`c/fvapi_net.c`); every wait + every repetition is here, over a
`System` that a test can script. -/
namespace Fvapi.Sys.Net

@[extern "fvapi_net_listen"]
private opaque listenRaw (port : UInt16) (backlog : UInt32) : IO (Except Nat Nat)

@[extern "fvapi_net_port"]
private opaque portRaw (fd : UInt32) : IO (Except Nat Nat)

@[extern "fvapi_net_accept"]
private opaque acceptRaw (listener : UInt32) : IO (Except Nat Nat)

@[extern "fvapi_net_poll"]
private opaque pollRaw (fd : Int32) (writes : Bool) (stop : Int32) (milliseconds : UInt32) :
    IO (Except Nat Nat)

@[extern "fvapi_net_receive"]
private opaque receiveRaw (fd : UInt32) (most : UInt32) : IO (Except Nat ByteArray)

@[extern "fvapi_net_send"]
private opaque sendRaw (fd : UInt32) (bytes : @& ByteArray) (offset : USize) : IO (Except Nat Nat)

@[extern "fvapi_net_shut"]
private opaque shutRaw (fd : UInt32) : IO (Except Nat Nat)

@[extern "fvapi_net_close"]
private opaque closeRaw (fd : UInt32) : IO (Except Nat Nat)

@[extern "fvapi_net_signals"]
private opaque signalsRaw : IO (Except Nat Nat)

@[extern "fvapi_net_exit"]
private opaque exitRaw (code : UInt8) : IO Unit

@[extern "fvapi_net_forget"]
private opaque forgetRaw (path : @& String) : IO (Except Nat Nat)

@[extern "fvapi_net_notify"]
private opaque notifyRaw (path text : @& String) : IO (Except Nat Nat)

/-- Linux's numbers of the errors that a loop goes on behind. -/
private def interrupted : Nat := 4
private def again : Nat := 11

/-- A connection that did not come about: aborted, or an error of the network that waited on it
(accept(2)): ENETDOWN, EPROTO, ENOPROTOOPT, EHOSTDOWN, ENONET, EHOSTUNREACH, EOPNOTSUPP,
ENETUNREACH. -/
private def stillborn : List Nat := [103, 100, 71, 92, 112, 64, 113, 95, 101]

/-- What a wait came to. -/
structure Ready where
  /-- The next call on the descriptor does not block; it may say that the connection is broken. -/
  socket : Bool
  stop : Bool

/-- What the loops ask of the system for one descriptor. -/
structure System where
  /-- Milliseconds that never go back. -/
  now : IO Nat
  poll : (writes stoppable : Bool) → (milliseconds : Nat) → IO (Except Nat Ready)
  receive : (most : Nat) → IO (Except Nat ByteArray)
  send : ByteArray → (offset : Nat) → IO (Except Nat Nat)
  shut : IO Unit

/-- Raised by SIGTERM + SIGINT, for good. -/
structure Stop where
  private fd : UInt32

private def ready (bits : Nat) : Ready := ⟨bits % 2 = 1, 2 ≤ bits⟩

def system (stop : Stop) (fd : UInt32) : System where
  now := IO.monoMsNow
  poll writes stoppable milliseconds := return (← pollRaw fd.toInt32 writes
    (if stoppable then stop.fd.toInt32 else -1) (min milliseconds 1000000000).toUInt32).map ready
  receive most := receiveRaw fd (min most 65536).toUInt32
  send bytes offset := sendRaw fd bytes offset.toUSize
  shut := discard (shutRaw fd)

/-- What came of waiting for bytes. -/
inductive Got
  | bytes (piece : ByteArray)
  /-- The peer has shut its side. -/
  | ended
  | late
  | stopped
  | broken (error : Nat)

/-- Up to `most` bytes, not after `deadline`; where the wait is stoppable a stop goes first. -/
partial def receive (system : System) (most deadline : Nat) (stoppable : Bool := false) :
    IO Got := do
  let now ← system.now
  if deadline ≤ now then return .late
  match ← system.poll false stoppable (deadline - now) with
  | .error error =>
    if error = interrupted then receive system most deadline stoppable else return .broken error
  | .ok ready =>
    if ready.stop then return .stopped
    if !ready.socket then return ← receive system most deadline stoppable
    match ← system.receive most with
    | .ok piece => return if piece.isEmpty then .ended else .bytes piece
    | .error error =>
      if error = interrupted ∨ error = again then receive system most deadline stoppable
      else return .broken error

/-- What came of sending. -/
inductive Sent
  | all
  | late
  | broken (error : Nat)

/-- All the bytes, as long as some go out every `stall` ms, not after `deadline`. -/
partial def send (system : System) (bytes : ByteArray) (stall deadline : Nat) : IO Sent := do
  go 0 (← system.now)
where
  /-- `since`: when the last of them went out. A descriptor that is called ready + takes none is no
  progress. -/
  go (offset since : Nat) : IO Sent := do
    if bytes.size ≤ offset then return .all
    let now ← system.now
    if min deadline (since + stall) ≤ now then return .late
    match ← system.send bytes offset with
    -- None of a text that is not empty: no call says when some would go (EIO).
    | .ok 0 => return .broken 5
    | .ok count => go (offset + count) now
    | .error error =>
      if error = interrupted then return ← go offset since
      if error ≠ again then return .broken error
      wait offset since
  wait (offset since : Nat) : IO Sent := do
    let now ← system.now
    let last := min deadline (since + stall)
    if last ≤ now then return .late
    match ← system.poll true false (last - now) with
    | .ok ready => if ready.socket then go offset since else wait offset since
    | .error error => if error = interrupted then wait offset since else return .broken error

/-- What still comes is thrown away, so that the peer reads the last reply before the end: an unread
byte at the close would tear the connection down. -/
partial def drain (system : System) (most deadline : Nat) : IO Unit := do
  if most = 0 then return
  if let .bytes piece ← receive system most deadline then drain system (most - piece.size) deadline

/-- One connection. -/
structure Peer where
  private fd : UInt32
  private closed : IO.Ref Bool

/-- Its one owner ends it once; the number may be another connection's right behind that. -/
def Peer.close (peer : Peer) : IO Unit := do
  unless ← peer.closed.swap true do discard (closeRaw peer.fd)

def Peer.system (peer : Peer) (stop : Stop) : System := Net.system stop peer.fd

structure Listener where
  private fd : UInt32

inductive Accepted
  | peer (peer : Peer)
  | stopped
  /-- This one did not come about; another may. -/
  | failed (error : Nat)

/-- The next connection. One thread at a time asks. -/
partial def Listener.accept (listener : Listener) (stop : Stop) : IO Accepted := do
  match ← pollRaw listener.fd.toInt32 false stop.fd.toInt32 1000000000 with
  | .error error => if error = interrupted then listener.accept stop else return .failed error
  | .ok bits =>
    if (ready bits).stop then return .stopped
    match ← acceptRaw listener.fd with
    | .ok fd => return .peer ⟨fd.toUInt32, ← IO.mkRef false⟩
    | .error error =>
      if error = interrupted ∨ error = again ∨ error ∈ stillborn then listener.accept stop
      else return .failed error

/-- Port 0 = one that is free. The backlog = the connections that wait for a thread. -/
def listen (port : UInt16) (backlog : UInt32 := 128) : IO (Except Nat (Listener × Nat)) := do
  match ← listenRaw port backlog with
  | .error error => return .error error
  | .ok fd => return (← portRaw fd.toUInt32).map (⟨fd.toUInt32⟩, ·)

/-- From here on SIGTERM + SIGINT end no process: they raise the stop. -/
def signals : IO (Except Nat Stop) :=
  return (← signalsRaw).map (⟨·.toUInt32⟩)

def Stop.raised (stop : Stop) : IO Bool := do
  match ← pollRaw (-1) false stop.fd.toInt32 0 with
  | .ok bits => return (ready bits).stop
  | .error _ => return false

/-- Until it is raised, `milliseconds` at most. -/
partial def Stop.wait (stop : Stop) (milliseconds : Nat) : IO Bool := do
  let start ← IO.monoMsNow
  match ← pollRaw (-1) false stop.fd.toInt32 (min milliseconds 1000000000).toUInt32 with
  | .ok bits => return (ready bits).stop
  | .error _ => stop.wait (milliseconds - ((← IO.monoMsNow) - start))

/-- The process ends now, whatever its threads do. -/
def exit (code : UInt8) : IO Unit := exitRaw code

/-- Where `exit(3)` ends the process, which nobody can tell the service (a store that is broken, a
runtime without memory), this file goes, then everything at once, whatever its threads do. -/
def forget (path : Option String) : IO (Except Nat Nat) := forgetRaw (path.getD "")

/-- One word to the supervisor (sd_notify(3)): `READY=1`, `WATCHDOG=1`, `STOPPING=1`. Where there is
none nobody is told. -/
def notify (text : String) : IO Unit := do
  if let some path ← IO.getEnv "NOTIFY_SOCKET" then discard (notifyRaw path text)

end Fvapi.Sys.Net
