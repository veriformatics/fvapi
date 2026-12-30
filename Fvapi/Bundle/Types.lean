import Fvapi.Json.Value

/-! The words that a bundle's program + its reviewed text share (contract
`docs/contracts/U8-bundles.md`). -/
namespace Fvapi.Bundle

abbrev Bytes := ByteArray

structure File where
  path : String
  bytes : Bytes
  deriving DecidableEq

/-- A bundle's files in their order; the first one is its manifest. -/
abbrev Content := List File

/-- Why a byte string is no archive or no bundle: a hint for the reader of a message, no promise. -/
inductive Cause
  | size | header | path | order | padding | «end» | manifest | files
  deriving Repr, DecidableEq

/-! The members of a manifest (B1). -/

/-- A file of the archive. -/
structure Listed where
  path : String
  bytes : Nat
  sha256 : String
  deriving Repr, DecidableEq

/-- What stands behind one target: the axioms that its proof rests on + the place of the export that
holds it (the member `export`). -/
structure Proved where
  axioms : List String
  place : Nat
  deriving Repr, DecidableEq

/-- One text of the exporter, cut into pieces: the axioms that it holds beside its targets, its
size, the SHA-256 of each piece + of the whole. -/
structure Export where
  axioms : List String
  bytes : Nat
  pieces : List String
  sha256 : String
  deriving Repr, DecidableEq

/-- A file that holds something of others (a member of `third_party`). -/
structure Foreign where
  path : String
  licence : String
  source : String
  deriving Repr, DecidableEq

/-- `entry` = the entry's own members as the wire has them; no `foreign` = no `third_party`. -/
structure Manifest where
  entry : Fvapi.Json.Value
  files : List Listed
  profile : String
  proofs : List Proved
  exports : List Export
  foreign : List Foreign

/-- An archive that keeps every rule: its manifest + the files beside it. -/
structure Bundle where
  manifest : Manifest
  files : Content

/-- One step of unpacking below a new directory; a way = the names from it on. -/
inductive Step
  | directory (way : List String)
  | file (way : List String) (bytes : Bytes)
  deriving DecidableEq

def Step.way : Step → List String
  | .directory way | .file way _ => way

end Fvapi.Bundle
