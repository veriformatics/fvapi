import Fvapi.Store.Payloads

namespace Fvapi.Store

open Fvapi.Json

inductive Declaration where
  | format (value : String)
  | kind (value : String)
  | version (value : Nat)
  | feature (value : String)
  deriving Repr, DecidableEq

inductive CorruptStage where
  | reference | node | length | digest | genericEnvelope | expectedKind | payload | graph | current
  deriving Repr, DecidableEq

inductive ReadError where
  | corrupt (stage : CorruptStage)
  | unsupported (declaration : Declaration)
  | io (operation : String) (errno : Nat) (secondary : Option (String × Nat))
  deriving Repr, DecidableEq

inductive SourceRead where
  | missing
  | wrongNode
  | io (operation : String) (errno : Nat) (secondary : Option (String × Nat))
  | bytes (bytes : Bytes)
  deriving Repr, DecidableEq

inductive ObjectValue where
  | blob (bytes : Bytes)
  | record (kind : Kind) (payload : Value)
  deriving Repr

def makeEnvelope (kind : Kind) (p : Value) : Value := Value.object [
  ("format", .str "fvapi.store.v1"), ("kind", .str (kindName kind)),
  ("version", .int 1), ("requires", .arr []), ("payload", p)]

end Fvapi.Store
