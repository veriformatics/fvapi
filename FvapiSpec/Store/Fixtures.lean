import FvapiSpec.Store.Surface

/-! Public synthetic format fixtures; canonical bytes are defined here, not by a decoder. -/
namespace FvapiSpec.Store.Fixtures

open Fvapi.Json

def emptyHead : Value := jsonObject [("count", .int 0), ("blocks", .int 0)]
def emptyView : Value := jsonObject [("covered_operation", .int 0),
  ("tail_count", .int 0), ("tail_bytes", .int 0)]

def compatibility : Value := jsonObject [("format", .str "fvapi.store.write.v1"),
  ("version", .int 1), ("requires", .arr []), ("namespace", .str "sha256-v1"),
  ("authority", .str "effects-v1"), ("history", .str "append128-v1"),
  ("lock", .str "flock-v1"), ("commit", .str "root-last-v1")]

def genesis : Value := jsonObject [("caller_id", .str "founder"),
  ("store_id", .str "00000000000000000000000000000000"), ("number", .int 0),
  ("compatibility", compatibility), ("last_operation", .int 0), ("last_request", .int 0),
  ("last_answer", .int 0), ("last_change_seq", .int 0), ("catalog_revision", .int 0),
  ("authority", emptyHead), ("requests", emptyHead), ("answers", emptyHead),
  ("changes", emptyHead), ("views", jsonObject (indexNames.map fun name => (name, emptyView))),
  ("created_ms", .int 0)]

def genesisBytes : Bytes := FvapiSpec.Json.canonical (makeEnvelope .generation genesis)

def current (generation : RecordRef .generation) : Value := jsonObject [
  ("format", .str "fvapi.store.current.v1"), ("generation", refValue generation.erase),
  ("number", .int 0)]

def genesisAddress : Digest :=
  ⟨"df85dfbabba39368359ec48762e64f06f4c1cd8c2159cbc904234fa4616567f7"⟩

def genesisReference : RecordRef .generation := ⟨genesisAddress, 1124⟩
def currentBytes : Bytes := FvapiSpec.Json.canonical (current genesisReference)
def currentAddress : Digest :=
  ⟨"9a570bc35535000c958788d4893d00a4b32c338e032c3d6eb23c8414008caf4e"⟩

def binaryBlob : Bytes := [0x00, 0xff, 0x0a]
def binaryAddress : Digest :=
  ⟨"712450d3c4a79eea9509e75dc1dacdeff58034df538536cfae2da882bd8a0c50"⟩

end FvapiSpec.Store.Fixtures
