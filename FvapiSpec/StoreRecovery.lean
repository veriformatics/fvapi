import FvapiSpec.Store.Startup
import FvapiSpec.StoreNative

/-! U4B, O4: what a file system holds, as the reviewed opening of a store reads it (contract
`docs/contracts/U4B-native.md` § 4). -/
namespace FvapiSpec.StoreNative

open FvapiSpec.Store

/-- What the file at a path says. -/
def content (image : Image) (root : Nat) (path : List String) : SourceRead :=
  match image.resolve root path with
  | none => .missing
  | some node => if node.kind = .regular then .bytes node.bytes else .wrongNode

/-- Where a key's object is, below the store's directory. -/
def keyComponents (key : ObjectKey) : List String :=
  let hex := key.digest.hex.toList
  [match key.space with | .blob => "blobs" | .record => "records",
   String.ofList (hex.take 2), String.ofList (hex.drop 2)]

/-- The store's own directories are there + its lock. -/
def furnished (image : Image) (root : Nat) : Bool :=
  (["records", "blobs", "tmp"].all fun name =>
    (image.resolve root [name]).any fun node => node.kind == .directory) &&
  (image.resolve root ["LOCK"]).any fun node => node.kind == .regular

/-- All that an opening of the store reads. -/
def offered (root : Nat) (image : Image) : StartupObservations where
  beforeRead := if furnished image root then .ok () else .error (.corrupt .node)
  current := content image root ["CURRENT"]
  objects := fun key => content image root (keyComponents key)
  adoption := .ok ()

/-- What the reviewed opening makes of a file system. -/
def Opens (hash : Hash) (limits : Limits) (root : Nat) (image : Image)
    (result : Except ReadError State) : Prop :=
  ∃ events, StartupOutcome hash limits (offered root image) result events

end FvapiSpec.StoreNative
