import Fvapi.Store.Objects
import Fvapi.Store.Graph
import FvapiSpec.Store.Surface
import FvapiSpec.StoreModel

/-! Constructor-only audit adapters. The reviewed storage relations remain independent. -/
namespace FvapiSpec.Store.Formats

namespace Convert

abbrev P := Fvapi.Store.Kind
abbrev S := FvapiSpec.Store.Kind

def kind : P → S
  | .entryRevision => .entryRevision | .rowOrigin => .rowOrigin | .rowRevision => .rowRevision
  | .rowAttempt => .rowAttempt | .requestContent => .requestContent
  | .requestRecord => .requestRecord | .answer => .answer
  | .verificationProfile => .verificationProfile | .challenge => .challenge | .evidence => .evidence
  | .admissionReceipt => .admissionReceipt | .deliveryReceipt => .deliveryReceipt
  | .segment => .segment | .historyNode => .historyNode | .indexChunk => .indexChunk
  | .indexCheckpoint => .indexCheckpoint | .generation => .generation

def kindBack : S → P
  | .entryRevision => .entryRevision | .rowOrigin => .rowOrigin | .rowRevision => .rowRevision
  | .rowAttempt => .rowAttempt | .requestContent => .requestContent
  | .requestRecord => .requestRecord | .answer => .answer
  | .verificationProfile => .verificationProfile | .challenge => .challenge | .evidence => .evidence
  | .admissionReceipt => .admissionReceipt | .deliveryReceipt => .deliveryReceipt
  | .segment => .segment | .historyNode => .historyNode | .indexChunk => .indexChunk
  | .indexCheckpoint => .indexCheckpoint | .generation => .generation

def scalar : Fvapi.Store.Scalar → FvapiSpec.Store.Scalar
  | .number => .number | .positive => .positive | .boolean => .boolean | .ident => .ident
  | .token => .token | .id128 => .id128 | .sha256 => .sha256 | .profileId => .profileId
  | .digest => .digest | .label => .label | .spdx => .spdx | .source => .source
  | .leanName => .leanName | .text lo hi => .text lo hi | .integer lo hi => .integer lo hi
  | .literal value => .literal value

mutual
def schema : Fvapi.Store.Schema → FvapiSpec.Store.Schema
  | .scalar k => .scalar (scalar k)
  | .array lo hi item => .array lo hi (schema item)
  | .record fields => .record (fieldsOf fields)
  | .union branches => .union (branchesOf branches)
  | .object => .object

def fieldsOf : List Fvapi.Store.Field → List FvapiSpec.Store.Field
  | [] => []
  | (name, needed, item) :: rest => (name, needed, schema item) :: fieldsOf rest

def branchesOf : List Fvapi.Store.Schema → List FvapiSpec.Store.Schema
  | [] => []
  | item :: rest => schema item :: branchesOf rest
end

def declaration : Fvapi.Store.Declaration → FvapiSpec.Store.Declaration
  | .format value => .format value | .kind value => .kind value
  | .version value => .version value | .feature value => .feature value

def stage : Fvapi.Store.CorruptStage → FvapiSpec.Store.CorruptStage
  | .reference => .reference | .node => .node | .length => .length | .digest => .digest
  | .genericEnvelope => .genericEnvelope | .expectedKind => .expectedKind
  | .payload => .payload | .graph => .graph | .current => .current

def error : Fvapi.Store.ReadError → FvapiSpec.Store.ReadError
  | .corrupt value => .corrupt (stage value)
  | .unsupported value => .unsupported (declaration value)
  | .io op errno secondary => .io op errno secondary

def digest (value : Fvapi.Store.Digest) : FvapiSpec.Store.Digest := ⟨value.hex⟩
def digestBack (value : FvapiSpec.Store.Digest) : Fvapi.Store.Digest := ⟨value.hex⟩
def blob (value : Fvapi.Store.BlobRef) : FvapiSpec.Store.BlobRef :=
  ⟨digest value.digest, value.bytes⟩
def blobBack (value : FvapiSpec.Store.BlobRef) : Fvapi.Store.BlobRef :=
  ⟨digestBack value.digest, value.bytes⟩
def record (value : Fvapi.Store.AnyRecordRef) : FvapiSpec.Store.AnyRecordRef :=
  ⟨kind value.kind, digest value.digest, value.bytes⟩
def recordBack (value : FvapiSpec.Store.AnyRecordRef) : Fvapi.Store.AnyRecordRef :=
  ⟨kindBack value.kind, digestBack value.digest, value.bytes⟩

def object : Fvapi.Store.ObjectRef → FvapiSpec.Store.ObjectRef
  | .blob value => .blob (blob value) | .record value => .record (record value)
def objectBack : FvapiSpec.Store.ObjectRef → Fvapi.Store.ObjectRef
  | .blob value => .blob (blobBack value) | .record value => .record (recordBack value)

def sourceBack : FvapiSpec.Store.SourceRead → Fvapi.Store.SourceRead
  | .missing => .missing | .wrongNode => .wrongNode
  | .io op errno secondary => .io op errno secondary
  | .bytes value => .bytes (FvapiSpec.StoreModel.fromBytes value)

def value : Fvapi.Store.ObjectValue → FvapiSpec.Store.ObjectValue
  | .blob bytes => .blob (FvapiSpec.StoreModel.toBytes bytes)
  | .record k payload => .record (kind k) payload

def hashBack (hash : FvapiSpec.Store.Hash) : Fvapi.Store.Hash :=
  fun bytes => digestBack (hash (FvapiSpec.StoreModel.toBytes bytes))

def read (hash : FvapiSpec.Store.Hash) (ref : FvapiSpec.Store.ObjectRef)
    (source : FvapiSpec.Store.SourceRead) :
    Except FvapiSpec.Store.ReadError FvapiSpec.Store.ObjectValue :=
  ((Fvapi.Store.readObject (hashBack hash) (objectBack ref) (sourceBack source)).mapError error).map
    value

def scalarBack : FvapiSpec.Store.Scalar → Fvapi.Store.Scalar
  | .number => .number | .positive => .positive | .boolean => .boolean | .ident => .ident
  | .token => .token | .id128 => .id128 | .sha256 => .sha256 | .profileId => .profileId
  | .digest => .digest | .label => .label | .spdx => .spdx | .source => .source
  | .leanName => .leanName | .text lo hi => .text lo hi | .integer lo hi => .integer lo hi
  | .literal value => .literal value

mutual
def schemaBack : FvapiSpec.Store.Schema → Fvapi.Store.Schema
  | .scalar k => .scalar (scalarBack k)
  | .array lo hi item => .array lo hi (schemaBack item)
  | .record fields => .record (fieldsBack fields)
  | .union branches => .union (branchesBack branches)
  | .object => .object

def fieldsBack : List FvapiSpec.Store.Field → List Fvapi.Store.Field
  | [] => []
  | (name, needed, item) :: rest => (name, needed, schemaBack item) :: fieldsBack rest

def branchesBack : List FvapiSpec.Store.Schema → List Fvapi.Store.Schema
  | [] => []
  | item :: rest => schemaBack item :: branchesBack rest
end

def declarationBack : FvapiSpec.Store.Declaration → Fvapi.Store.Declaration
  | .format value => .format value | .kind value => .kind value
  | .version value => .version value | .feature value => .feature value

def stageBack : FvapiSpec.Store.CorruptStage → Fvapi.Store.CorruptStage
  | .reference => .reference | .node => .node | .length => .length | .digest => .digest
  | .genericEnvelope => .genericEnvelope | .expectedKind => .expectedKind
  | .payload => .payload | .graph => .graph | .current => .current

def errorBack : FvapiSpec.Store.ReadError → Fvapi.Store.ReadError
  | .corrupt value => .corrupt (stageBack value)
  | .unsupported value => .unsupported (declarationBack value)
  | .io op errno secondary => .io op errno secondary

def source : Fvapi.Store.SourceRead → FvapiSpec.Store.SourceRead
  | .missing => .missing | .wrongNode => .wrongNode
  | .io op errno secondary => .io op errno secondary
  | .bytes value => .bytes (FvapiSpec.StoreModel.toBytes value)

def valueBack : FvapiSpec.Store.ObjectValue → Fvapi.Store.ObjectValue
  | .blob bytes => .blob (FvapiSpec.StoreModel.fromBytes bytes)
  | .record k payload => .record (kindBack k) payload

def hash (observed : Fvapi.Store.Hash) : FvapiSpec.Store.Hash :=
  fun bytes => digest (observed (FvapiSpec.StoreModel.fromBytes bytes))

def space : Fvapi.Store.Space → FvapiSpec.Store.Space
  | .blob => .blob | .record => .record

def spaceBack : FvapiSpec.Store.Space → Fvapi.Store.Space
  | .blob => .blob | .record => .record

def key (value : Fvapi.Store.ObjectKey) : FvapiSpec.Store.ObjectKey :=
  ⟨space value.space, digest value.digest⟩

def keyBack (value : FvapiSpec.Store.ObjectKey) : Fvapi.Store.ObjectKey :=
  ⟨spaceBack value.space, digestBack value.digest⟩

def shade : Fvapi.Store.Shade → FvapiSpec.Store.Shade
  | .gray => .gray | .black => .black

def shadeBack : FvapiSpec.Store.Shade → Fvapi.Store.Shade
  | .gray => .gray | .black => .black

def cacheEntry (value : Fvapi.Store.CacheEntry) : FvapiSpec.Store.CacheEntry :=
  ⟨key value.key, FvapiSpec.StoreModel.toBytes value.bytes, shade value.shade⟩

def cacheEntryBack (value : FvapiSpec.Store.CacheEntry) : Fvapi.Store.CacheEntry :=
  ⟨keyBack value.key, FvapiSpec.StoreModel.fromBytes value.bytes, shadeBack value.shade⟩

def cache (values : Fvapi.Store.ReadCache) : FvapiSpec.Store.ReadCache := values.map cacheEntry

def cacheBack (values : FvapiSpec.Store.ReadCache) : Fvapi.Store.ReadCache :=
  values.map cacheEntryBack

def world (value : Fvapi.Store.World) : FvapiSpec.Store.World := {
  bytes := fun ref => (value.bytes (objectBack ref)).map FvapiSpec.StoreModel.toBytes
  records := fun ref => value.records (recordBack ref)
}

def worldBack (value : FvapiSpec.Store.World) : Fvapi.Store.World := {
  bytes := fun ref => (value.bytes (object ref)).map FvapiSpec.StoreModel.fromBytes
  records := fun ref => value.records (record ref)
}

def checkedInput (input : Fvapi.Store.CheckedInput) : FvapiSpec.Store.CheckedInput := {
  before := FvapiSpec.StoreModel.toState input.before
  command := FvapiSpec.StoreModel.toCommand input.command
  facts := FvapiSpec.StoreModel.toFacts input.facts
  address := fun ref => FvapiSpec.StoreModel.toAnyRecordRef
    (input.address (FvapiSpec.StoreModel.fromLogicalRef ref))
  objects := fun objectKey => source (input.objects (keyBack objectKey))
}

end Convert

/-- Bind only the five format/read fields; the remaining mechanisms belong to their own units. -/
def bindFormats (base : PureSurface) : PureSurface := {
  base with
  decodeRecord := fun kind bytes =>
    (Fvapi.Store.decodeRecord (Convert.kindBack kind)
      (FvapiSpec.StoreModel.fromBytes bytes)).mapError Convert.error
  encodeRecord := fun kind payload => FvapiSpec.StoreModel.toBytes
    (Fvapi.Store.encodeRecord (Convert.kindBack kind) payload)
  decodeCurrent := fun bytes =>
    (Fvapi.Store.decodeCurrent (FvapiSpec.StoreModel.fromBytes bytes)).mapError Convert.error
  encodeCurrent := fun value => FvapiSpec.StoreModel.toBytes (Fvapi.Store.encodeCurrent value)
  readObject := Convert.read
}

/-- Constructor-only view adapter; every unbound field remains the supplied base's field. -/
def bindIndex (base : PureSurface) : PureSurface := {
  base with
  index := fun state kind =>
    (Fvapi.Store.index (FvapiSpec.StoreModel.fromState state)
      (FvapiSpec.StoreModel.fromIndexKind kind)).map FvapiSpec.StoreModel.toIndexItem
}

/-- Checkpoint encode/query callbacks preserve the independent caller's values exactly. -/
def bindCheckpoint (base : PureSurface) : PureSurface := {
  base with
  checkpoint := fun encode state kind covered limits =>
    ((Fvapi.Store.checkpoint (fun event => encode (FvapiSpec.StoreModel.toEvent event))
      (FvapiSpec.StoreModel.fromState state) (FvapiSpec.StoreModel.fromIndexKind kind) covered
      limits.tailOperations limits.tailBytes).mapError FvapiSpec.StoreModel.toError).map
        FvapiSpec.StoreModel.toCheckpoint
  adoptCheckpoint := fun encode state old proposed limits =>
    ((Fvapi.Store.adoptCheckpoint (fun event => encode (FvapiSpec.StoreModel.toEvent event))
      (FvapiSpec.StoreModel.fromState state) (FvapiSpec.StoreModel.fromCheckpoint old)
      (FvapiSpec.StoreModel.fromCheckpoint proposed)
      limits.tailOperations limits.tailBytes).mapError
        FvapiSpec.StoreModel.toError).map FvapiSpec.StoreModel.toCheckpoint
}

/-- Complete cursor allocation binds the same checked native allocator used by page emission. -/
def bindAllocation (base : PureSurface) : PureSurface := {
  base with
  allocateCursor := fun limits table now context position retained pinned entropy =>
    ((Fvapi.Store.allocateCursor (FvapiSpec.StoreModel.fromLimits limits)
      (table.map FvapiSpec.StoreModel.fromCursor) now
      (FvapiSpec.StoreModel.fromCursorContext context) position retained pinned
      (entropy.map FvapiSpec.StoreModel.fromEntropy)).mapError FvapiSpec.StoreModel.toPinError).map
        fun result => (FvapiSpec.StoreModel.toCursor result.1,
          result.2.map FvapiSpec.StoreModel.toEntropy)
}

/-- E-A28: explicit native output-shape residual, restricted to admissible serialized bytes. -/
def Sha256Output32 : Prop :=
  ∀ bytes : ByteArray, bytes.size ≤ Fvapi.Store.maxNumber → (Fvapi.Hash.sha256 bytes).size = 32

/-- The same residual for the function a store is given: over serialized bytes it answers a digest.
Nothing else is assumed of it (not that two inputs differ). -/
def HashShape (hash : Fvapi.Store.Hash) : Prop :=
  ∀ bytes : Fvapi.Store.Bytes, bytes.size ≤ Fvapi.Store.maxNumber →
    Fvapi.Store.Hex 64 (hash bytes).hex

/-- The outer node caller is explicit; append claims validate it before native hashing. -/
def bindHistory (caller : String) (base : PureSurface) : PureSurface := {
  base with
  appendDirectory := fun old added =>
    ((Fvapi.Store.appendDirectory caller Fvapi.Store.sha256 (FvapiSpec.StoreModel.fromHead old)
      (added.map FvapiSpec.StoreModel.fromBlock)).mapError FvapiSpec.StoreModel.toError).map
        FvapiSpec.StoreModel.toHead
  seek := fun directory position =>
    (Fvapi.Store.seek (FvapiSpec.StoreModel.fromDirectory directory) position).map fun result =>
      (result.1.map FvapiSpec.StoreModel.toHistoryRef, FvapiSpec.StoreModel.toBlock result.2)
}

end FvapiSpec.Store.Formats
