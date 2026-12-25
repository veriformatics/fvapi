import FvapiSpec.Store.Surface

/-! Public synthetic format fixtures; canonical bytes are defined here, not by a decoder. -/
namespace FvapiSpec.Store.Fixtures

open Fvapi.Json

def emptyHead : Value := jsonObject [("count", .int 0), ("blocks", .int 0)]
def emptyView : Value := jsonObject [("covered_operation", .int 0),
  ("tail_count", .int 0), ("tail_bytes", .int 0)]

def compatibility : Value := jsonObject [("format", .str "fvapi.store.write.v1"),
  ("version", .int 1), ("requires", .arr []), ("namespace", .str "sha256-v1"),
  ("authority", .str "effects-v1"), ("history", .str "append1024-v1"),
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
  ⟨"6dce8f513ca3bdbde7829f286a3390197ffb042acfb5abfe8542e160b40f7ae8"⟩

def genesisReference : RecordRef .generation := ⟨genesisAddress, 1125⟩
def currentBytes : Bytes := FvapiSpec.Json.canonical (current genesisReference)
def currentAddress : Digest :=
  ⟨"29109f09a8787570b5a50c1a7140fda55abdfd0c390bd2ab804c8b9d486e7b12"⟩

def binaryBlob : Bytes := [0x00, 0xff, 0x0a]
def binaryAddress : Digest :=
  ⟨"712450d3c4a79eea9509e75dc1dacdeff58034df538536cfae2da882bd8a0c50"⟩

end FvapiSpec.Store.Fixtures
