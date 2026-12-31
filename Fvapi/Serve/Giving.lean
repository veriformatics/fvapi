import Fvapi.Lookup
import Fvapi.Serve.Types

/-! What a name under `/v1/bundles` stands for (`docs/contracts/U8-bundles.md` C1 + C2,
`docs/contracts/U10-check.md` F3): an archive of the store; a piece of it or a certificate, a file
beside the store. Over any `Shelf`, as `Fvapi.Serve.Checking`. -/
namespace Fvapi.Serve.Giving

open Fvapi.Json Fvapi.Store
open Fvapi.Lookup (SealedRoot.archive? SealedRoot.piece)

/-- The files' kinds: each has a directory of this name in the state. -/
inductive Beside where
  | piece
  | certificate

structure Shelf (m : Type → Type) where
  /-- What is seen of the newest root. -/
  look : {α : Type} → (SealedRoot → α) → m (Except RuntimeError α)
  /-- The file of this SHA-256, which has so many bytes, where somebody has said; or a word for what
  is wrong with it. Whether they are the ones of that name is not looked at. -/
  file : Beside → (sha256 : String) → (size : Option Nat) → m (Except String ByteArray)

/-- An offered object that is not what it should be, for the record of events: never its name. -/
def damaged (what why : String) : Value :=
  .object [("tag", .str "damaged"), ("what", .str what), ("why", .str why)]

variable {m : Type → Type} [Monad m] (hash : Hash) (shelf : Shelf m)

/-- The root is let go before a file is touched. -/
def give (caller archive : String) : (piece : Option String) → m Outcome
  | none => do
    match ← shelf.look fun root => match SealedRoot.archive? root archive with
        | some bytes => (some bytes, false)
        | none => (none, Check.owns hash root.state caller archive) with
    | .error error => return .failed (DevRender.runtimeError error) false
    | .ok (some bytes, _) => return .object bytes
    | .ok (none, false) => return .nothing
    | .ok (none, true) => match ← shelf.file .certificate archive none with
      | .error why => return .failed (damaged "certificate" why) false
      | .ok bytes =>
        if (hash bytes).hex = archive then return .object bytes
        else return .failed (damaged "certificate" "digest") false
  | some piece => do
    match ← shelf.look fun root => SealedRoot.piece hash root archive piece with
    | .error error => return .failed (DevRender.runtimeError error) false
    | .ok .missing => return .nothing
    | .ok .damaged => return .failed (damaged "archive" "form") false
    | .ok (.found size) => match ← shelf.file .piece piece (some size) with
      | .error why => return .failed (damaged "piece" why) false
      | .ok bytes => return .object bytes

end Fvapi.Serve.Giving
