import Fvapi.Store.Fixtures
import tests.store.formats.GraphSmoke
import tests.store.formats.ChunkV2

open Fvapi.Json Fvapi.Store

private def replace (v : Value) (key : String) (value : Value) : Value :=
  match v with
  | .obj fields => Value.object ((fields.filter fun item => item.1 != key) ++ [(key, value)])
  | _ => Value.object [(key, value)]

private def expect (name : String) (actual expected : Except ReadError Value) : IO Unit := do
  let same := match actual, expected with
    | .ok a, .ok b => decide (a = b)
    | .error a, .error b => decide (a = b)
    | _, _ => false
  unless same do
    throw (IO.userError s!"store-formats: {name}: {repr actual}")

private def run : IO Unit := do
  let genesis := Fixtures.genesis
  let envelope := makeEnvelope .generation genesis
  let decideEnvelope := fun value => decodeRecord .generation (Fvapi.Json.print value).data.toList
  expect "genesis" (decodeRecord .generation Fixtures.genesisBytes) (.ok genesis)
  expect "current" (decodeCurrent Fixtures.currentBytes)
    (.ok (Fixtures.current Fixtures.genesisReference))
  expect "noncanonical" (decodeRecord .generation (Fixtures.genesisBytes ++ [10]))
    (.error (.corrupt .genericEnvelope))
  expect "malformed" (decodeRecord .generation [0xff]) (.error (.corrupt .genericEnvelope))
  expect "format" (decideEnvelope (replace envelope "format" (.str "fvapi.store.future")))
    (.error (.unsupported (.format "fvapi.store.future")))
  expect "kind" (decideEnvelope (replace envelope "kind" (.str "future-kind")))
    (.error (.unsupported (.kind "future-kind")))
  expect "version" (decideEnvelope (replace envelope "version" (.int 2)))
    (.error (.unsupported (.version 2)))
  expect "feature" (decideEnvelope (replace envelope "requires" (.arr [.str "alpha", .str "beta"])))
    (.error (.unsupported (.feature "alpha")))
  expect "feature-order"
    (decideEnvelope (replace envelope "requires" (.arr [.str "beta", .str "alpha"])))
    (.error (.corrupt .genericEnvelope))
  expect "generic-before-unsupported"
    (decideEnvelope (replace (replace envelope "format" (.str "future")) "payload" .null))
    (.error (.corrupt .genericEnvelope))
  expect "version-before-wrong-kind"
    (decideEnvelope (replace (replace envelope "kind" (.str "answer")) "version" (.int 2)))
    (.error (.unsupported (.version 2)))
  expect "feature-before-payload"
    (decideEnvelope (replace (replace envelope "requires" (.arr [.str "alpha"]))
      "payload" (Value.object [])))
    (.error (.unsupported (.feature "alpha")))
  expect "wrong-kind" (decideEnvelope (replace envelope "kind" (.str "answer")))
    (.error (.corrupt .expectedKind))
  expect "payload-extra"
    (decideEnvelope (replace envelope "payload" (replace genesis "extra" .null)))
    (.error (.corrupt .payload))
  expect "current-extra" (decodeCurrent (Fvapi.Json.print
    (replace (Fixtures.current Fixtures.genesisReference) "store_id" (.str "x"))).data.toList)
    (.error (.corrupt .current))
  expect "current-format" (decodeCurrent (Fvapi.Json.print
    (replace (Fixtures.current Fixtures.genesisReference) "format" (.str "future"))).data.toList)
    (.error (.corrupt .current))
  for (name, bytes, digest) in [
      ("genesis", Fixtures.genesisBytes, Fixtures.genesisAddress),
      ("current", Fixtures.currentBytes, Fixtures.currentAddress),
      ("binary", Fixtures.binaryBlob, Fixtures.binaryAddress)] do
    unless decide (sha256 bytes = digest) do
      throw (IO.userError s!"store-formats: {name} SHA-256")
  unless Fixtures.genesisBytes.length == 1125 && Fixtures.currentBytes.length == 170 do
    throw (IO.userError "store-formats: fixture lengths")
  let ref := ObjectRef.blob ⟨Fixtures.binaryAddress, 3⟩
  match readObject sha256 ref (.bytes Fixtures.binaryBlob) with
  | .ok (.blob bytes) =>
    unless decide (bytes = Fixtures.binaryBlob) do
      throw (IO.userError "store-formats: raw blob changed")
  | _ => throw (IO.userError "store-formats: binary blob JSON-decoded")
  let empty := ObjectRef.blob ⟨sha256 [], 0⟩
  match readObject sha256 empty (.bytes []) with
  | .ok (.blob []) => pure ()
  | _ => throw (IO.userError "store-formats: empty raw blob rejected")
  match readObject sha256 ref (.bytes [0, 0, 0]) with
  | .error (.corrupt .digest) => pure ()
  | _ => throw (IO.userError "store-formats: same-size tamper accepted")
  match readObject sha256 ref (.bytes [0]) with
  | .error (.corrupt .length) => pure ()
  | _ => throw (IO.userError "store-formats: wrong-size precedence")
  match readObject sha256 ref (.io "read" 5 (some ("close", 9))) with
  | .error (.io "read" 5 (some ("close", 9))) => pure ()
  | _ => throw (IO.userError "store-formats: IO attribution lost")
  let invalid := ObjectRef.blob ⟨⟨"bad"⟩, 3⟩
  match readObject sha256 invalid (.io "read" 5 none) with
  | .error (.corrupt .reference) => pure ()
  | _ => throw (IO.userError "store-formats: invalid reference precedence")
  let predecessor := replace genesis "previous" (refValue Fixtures.genesisReference.erase)
  unless decide (payloadEdges .generation predecessor = []) do
    throw (IO.userError "store-formats: predecessor became an operational edge")
  unless decide (payloadEdges .answer predecessor = [.record Fixtures.genesisReference.erase]) do
    throw (IO.userError "store-formats: typed operational edge omitted")
  StoreGraphSmoke.run
  StoreChunkV2.run
  IO.println "store-formats: codec/read/graph/sha256 controls passed"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => run; return 0
  | ["emit", name] =>
    let bytes ← match name with
      | "genesis" => pure Fixtures.genesisBytes
      | "current" => pure Fixtures.currentBytes
      | "binary" => pure Fixtures.binaryBlob
      | _ => throw (IO.userError "store-formats: unknown fixture")
    (← IO.getStdout).write bytes.toByteArray
    return 0
  | _ => return 2
